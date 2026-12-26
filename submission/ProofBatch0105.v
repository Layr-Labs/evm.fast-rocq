From Candidate Require Import ProofBatch0085 ProofBatch0101 ProofBatch0104 ProofBatch0102 ProofBatch0079 ProofBatch0094 ProofBatch0092 ProofBatch0099 ProofBatch0089 ProofBatch0053 ProofBatch0006 ProofBatch0000 ProofBatch0066 ProofBatch0033 ProofBatch0013 ProofBatch0001 ProofBatch0054 ProofBatch0023 ProofBatch0039 ProofBatch0003 ProofBatch0064 ProofBatch0073 ProofBatch0002 ProofBatch0056 ProofBatch0046 ProofBatch0080 ProofBatch0040 ProofBatch0011 ProofBatch0044 ProofBatch0051 ProofBatch0055 ProofBatch0005 ProofBatch0095 ProofBatch0007 ProofBatch0034 ProofBatch0088 ProofBatch0062 ProofBatch0012 ProofBatch0043 ProofBatch0074 ProofBatch0100 ProofBatch0022 ProofBatch0026 ProofBatch0021 ProofBatch0004 ProofBatch0057 ProofBatch0077 ProofBatch0084 ProofBatch0024 ProofBatch0059 ProofBatch0010 ProofBatch0096 ProofBatch0060 ProofBatch0075 ProofBatch0035 ProofBatch0093 ProofBatch0061 ProofBatch0067 ProofBatch0071 ProofBatch0081 ProofBatch0078 ProofBatch0019 ProofBatch0082 ProofBatch0083 ProofBatch0052 ProofBatch0045 ProofBatch0076 ProofBatch0072 ProofBatch0097 ProofBatch0091 ProofBatch0032 ProofBatch0086 ProofBatch0087 ProofBatch0069 ProofBatch0018 ProofBatch0014 ProofBatch0098 ProofBatch0036 ProofBatch0068 ProofBatch0063 ProofBatch0058 ProofBatch0009 ProofBatch0025 ProofBatch0029 ProofBatch0050 ProofBatch0037 ProofBatch0038 ProofBatch0020 ProofBatch0047 ProofBatch0008.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.

Module Qz2700.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz2567 Qz26f9 Qz2565 Qz2588 Qz2585 Qz2568 Qz257e Qz26fa Qz2569 Qz1a44 Qz21b1 Qz21b3 Qz20fd Qz242d Qz1f41 Qz1f42 Qzd62 Qzdb Qz3 Qz13d6 Qz436 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz12f9 Qz5 Qz1d.
Import Qz26fb Qz26fc Qz25fe Qz26fd Qz26fe Qz26ff.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_placed input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
head_orders msg tx s ->remaining_links s tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
cache_placement_step s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
refine(destruct_placement s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l a b D Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run _).
intros ws Low Top Work.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruct_warm_band s bs pl rows n bo arr tx log buf msg fence first Before After ws
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low Top).
- exact(destruct_alive_band ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Low Top Work).
- exact(destruct_getter_band ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Low Top Work).
- exact(destruct_move_band ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Low Top Work).
- exact(destruct_emit_band ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_deletion_band ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qz2700.

Module Qz2701.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qzc30 Qz50 Qz6b5 Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* The five handles read by lookup_indexes and child_access_rows.
   Keep the original height witness even when unrelated allocations
   move the heap cursor. *)
Definition read_peer (bs tx msg base:word 64) off:Prop:=
(base=bs /\off=72) \/ (base=tx /\ (off=8 \/off=40)) \/
(base=msg /\ (off=152 \/off=160)).

Definition read_peers {F}(s t:state 64 F)bs tx msg:Prop:=
forall base off,read_peer bs tx msg base off ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r.

Lemma read_peers_trans {F}(s u t:state 64 F)bs tx msg:
read_peers s u bs tx msg ->read_peers u t bs tx msg ->read_peers s t bs tx msg.
Proof.
intros A B b i P;destruct(A b i P)as(E & H);destruct(B b i P)as(D & G).
split;[now rewrite D|intros h r Slot R;apply G;[now rewrite E|exact(H h r Slot R)]].
Qed.

Lemma read_peers_same {F}(s t:state 64 F)bs tx msg:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->read_peers s t bs tx msg.
Proof.
intros E D B b i _;split;[unfold gas_cell;now rewrite E|].
intros h r _;exact(truncate_row_data s t h r E D B).
Qed.

Lemma read_peers_frame {F}(s t:state 64 F)bs tx msg:
state_frame t=state_frame s ->read_peers s t bs tx msg.
Proof.
intro E;apply read_peers_same;[exact(f_equal (@memory _ _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)].
Qed.

Lemma peer_location {F}(s:state 64 F)bs tx msg old fresh warm base off h r hp owns:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
read_peer bs tx msg base off ->gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
List.In r old \/ (List.In r fresh /\exists spec,List.In spec tx_rows /\record_offset spec=off /\base=tx) \/List.In r warm.
Proof.
intros B T W G P Slot Tr.
assert(Find:forall specs items spec,
List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->record_offset spec=off ->
(forall q,List.In q items ->List.In q((old++fresh)++warm)) ->List.In r items).
{ intros specs items spec Bind Member Off Inc.
destruct(row_binding_member _ _ _ _ spec Bind Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q items)by(rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Off,Slot in Read;injection Read as Same.
now rewrite(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 G q (Inc q I))) Same). }
destruct P as[(-> & ->)|[(-> & D)|(-> & D)]].
- left;apply(Find _ _ account_index_table B);[apply in_or_app;right;now left|reflexivity|].
intros;apply in_or_app;left;apply in_or_app;auto.
- right;left.
assert(Spec:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct D as[->| ->];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];split;[cbn;auto 10|reflexivity|cbn;auto 10|reflexivity]. }
destruct Spec as(spec & I & E);split;[|exists spec;auto].
apply(Find _ _ spec T I E);intros;apply in_or_app;left;apply in_or_app;auto.
- right;right;destruct D as[->| ->];
[apply(Find _ _ (Build_record_table 152 20 24 4) W)|apply(Find _ _ (Build_record_table 160 52 56 4) W)];
[cbn;auto|reflexivity|intros;apply in_or_app;auto|cbn;auto|reflexivity|intros;apply in_or_app;auto].
Qed.
End Qz2701.

Module Qz2702.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qzefa Qzdeb Qzefd Qzd6c Qz67b Qz9fd Qz1a91 Qz6b0 Qzd66 Qz889.
Import Qz2701 Qzdf9 Qza4 Qz9ec Qzc30 Qz6b5 Qze1d Qze55.
Import Qzed7 Qz222e Qz1d6f Qzd62 Qzdff Qze5 Qz45f Qz17 Qzed6 Qzef9 Qz50 Qzdea Qz5 Qz13e9 Qz162.
Import Qz1a88 Qz1efb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:= (fun s:state 64 F=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first).
Definition peers_effect(s t:state 64 F):=RM t /\read_peers s t bs tx msg.
Lemma peers_frame(s t:state 64 F):RM s ->state_frame t=state_frame s ->peers_effect s t.
Proof. intros R E;exact(conj(proj1(query_frame bs pl rows n bo arr tx log builder msg fence first s t R E))(read_peers_frame s t bs tx msg E)). Qed.
Lemma peers_trans(s u t:state 64 F):peers_effect s u ->peers_effect u t ->peers_effect s t.
Proof. intros(_ & A)(B & C);exact(conj B(read_peers_trans s u t bs tx msg A C)). Qed.

Lemma peers_heap_words(s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->peers_effect s t.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _) R
H D B Keep;split;[exact R|intros base off P].
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).

pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b size Group I Seg)as Low.
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Steps.

Import ListNotations.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@peers_effect F bs pl rows n bo arr tx log builder msg fence first).

Lemma peers_restore(o s t:state 64 F):
state_frame t=state_frame s ->E o s ->E o t.
Proof.
intros Frame A.
exact(peers_trans bs pl rows n bo arr tx log builder msg fence first o s t A
(peers_frame bs pl rows n bo arr tx log builder msg fence first s t (proj1 A) Frame)).
Qed.

Lemma peers_low(o s t:state 64 F):
E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k (map strlit ["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp & _ & _ & _ & H & Al & Max & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp (proj1 A) H
ltac:(unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H) Al (conj(N.le_refl _)Max)
(K (strlit "bs") ltac:(cbn;tauto)) (K (strlit "ts") ltac:(cbn;tauto)) D B Keep)as R.
refine(peers_trans bs pl rows n bo arr tx log builder msg fence first o s t A
(peers_heap_words bs pl rows n bo arr tx log builder msg fence first s t hp (proj1 A) R H D B _)).
intros a _;exact(Keep a).
Qed.

Lemma peers_operand(o s t:state 64 F):operand_heap s t ->E o s ->E o t.
Proof.
intros(G & D & B & W) A;refine(peers_low o s t A D B _ W);intros;now rewrite G.
Qed.

End Steps.
End Qz2702.

Module Qz2703.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qzc30 Qz50 Qz6b5 Qze1d Qze55.
Import Qz2701 Qz2702 Qz11d3 Qz183 Qz843.
Import Qz1a68 Qz17c2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Lemma peer_reads {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
read_peers s t bs tx msg ->memaddrs t=memaddrs s ->
beacon_reads s bs tx msg ->beacon_reads t bs tx msg.
Proof.
intros (h0 & _ & _ & _ & H0 & _) R P Dom
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,read_peer bs tx msg base off ->
gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
gas_cell t base off=Word(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,read_peer bs tx msg msg off ->linked_slot s msg off ->linked_slot t msg off).
{ intros off K L stop Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Slot & Tr);exists r;exact(Move msg off h0 r K Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 6) (proj2 Sc) Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ destruct(Move tx 8 ha a ltac:(unfold read_peer;auto 6) (proj2 Sa) Ra)as(S & T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) (proj2 Sb) Rb)as(S & T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[unfold read_peer;auto 6|exact Aa].
- apply Link;[unfold read_peer;auto 6|exact Ak].
Qed.
End Qz2703.

Module Qz2704.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qzc30 Qz50 Qz6b5 Qze1d Qze55.
Import Qz2701 Qz2702 Qz11d3 Qz183 Qz843.
Import Qz1a68 Qz17c2.
Import Qz2703 Qz1a6a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition pinned_reads {F}(origin x:state 64 F)bs tx msg:Prop:=
beacon_reads x bs tx msg /\
forall off,off=152 \/off=160 ->gas_cell x msg off=gas_cell origin msg off.

Lemma pinned_frame {F}(origin x y:state 64 F)bs tx msg:
state_frame y=state_frame x ->pinned_reads origin x bs tx msg ->pinned_reads origin y bs tx msg.
Proof.
intros E (R & K);split;[exact(beacon_reads_frame x y bs tx msg E R)|].
intros off I;change(gas_cell(state_frame y)msg off=gas_cell origin msg off);rewrite E;exact(K off I).
Qed.

Lemma pinned_peers {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
read_peers s t bs tx msg ->memaddrs t=memaddrs s ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros A B P D (R & K);split;[exact(Qz2703.peer_reads s t bs pl rows n bo arr tx log builder msg fence first A B P D R)|].
intros off I;rewrite(proj1(P msg off (or_intror(or_intror(conj eq_refl I)))));exact(K off I).
Qed.
End Qz2704.

Module Qz2705.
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
Import Qzd6b Qz1a59 Qz24a3 Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz352 Qz1bf Qz2b2 Qze5 Qzd8a Qz45b Qz17 Qz90 Qz10 Qzef9 Qz7e Qzf17 Qz50 Qz13e8 Qz1919 Qzd6c Qz1a51 Qz5 Qz1cd2 Qz1cd3 Qzc Qzed0.
Import Qz2704 Qz2702.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.


Lemma simple2_reads_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
let Q:=fun y=>(runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\pinned_reads a y bs tx msg) /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
(runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\pinned_reads a y bs tx msg)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->pinned_reads a out bs tx msg /\active_child out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (I & St).
split.
{ exact(conj(runtime_msg_state_frame x y bs pl rows n bo arr tx log builder msg fence first SF (proj1 I))
(pinned_frame a x y bs tx msg SF (proj2 I))). }
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Pcl z (set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I & E & C & _);exact(conj (proj2 I)(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
assert(Qu:Q u).
{ split.
- destruct(peers_low bs pl rows n bo arr tx log builder msg fence first z z u
(peers_frame bs pl rows n bo arr tx log builder msg fence first z z (proj1 Qz) eq_refl) D B
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto) ltac:(intros p H0;apply Words;lia))as(Ru & Peers).
exact(conj Ru(pinned_peers a z u bs pl rows n bo arr tx log builder msg fence first (proj1 Qz) Ru Peers D (proj2 Qz))).
- destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont";strlit "evm_empty"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(K & _).
split;[unfold active_child;rewrite K by (cbn;auto);exact Ez|].
split;[rewrite K by (cbn;auto);exact Cz|].
destruct Bz as(w & W0);exists w;rewrite K by (cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I & E & C & _);exact(conj (proj2 I)(conj E C)).
Qed.
End Qz2705.

Module Qz2706.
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
Import Qz1efd Qz2565 Qz2226 Qz2566 Qz1a55 Qz1a6b Qz13e7 Qzd62 Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz2d9 Qz352 Qz1bf Qz2b2 Qze5 Qzd8a Qzd57 Qz45b Qz17 Qz90 Qz2ff Qz10 Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz13e8 Qz1919 Qz5 Qz1cd2 Qz1cd3 Qz100d Qzc.
Import Qz1a68 Qz2704 Qz2702 Qz2705 Qzd6c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Context (head:state 64 F)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Inv:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (F:=F)).
Local Abbreviation Both:=(fun x=>Inv x /\Step x).

Definition destruct_catalog_sites main (start:state 64 F) lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Both x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Both z /\replay_extension x z bs tx msg.

Theorem destruct_catalog_flow main (start t:state 64 F) lower ev rec:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->destruct_catalog_sites main start lower ->
(forall x,Step x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first) ->
Inv s ->evaluate(frame_dispatch_call,s)=(None,t) ->Inv t /\replay_extension s t bs tx msg.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Tables Initial Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,y) ->finish_or_error r ->Both y /\replay_extension s y bs tx msg).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
refine(destruct_flow h y ev (fun u=>Both u /\replay_extension s u bs tx msg) r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z Mx Move ((Gx & Old) & Re);split.
2:{ refine(replay_trans s x z bs tx msg Re _).
pose proof(peers_operand bs pl rows n bo arr tx log builder msg fence first x x z Move
(peers_frame bs pl rows n bo arr tx log builder msg fence first x x (Tables x Old) eq_refl))as(Rz & Peers).
intros Rx;exact(pinned_peers x x z bs pl rows n bo arr tx log builder msg fence first
(Tables x Old) Rz Peers (proj1(proj2 Move)) (conj Rx(fun _ _=>eq_refl))). }
split.
+ exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Move Gx).
+ exact(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
- intros site f args x p ls rt v z Name At Here (Px & Re) En Call0 Bound.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px En Call0 Bound)as(Pz & Ext).
exact(conj Pz(replay_trans s x z bs tx msg Re Ext)).
- split;[|exact(replay_frame s h bs tx msg Eq)].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Initial)|].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op simple2_ops)by(right;now left).
split.
2:{ intros Rs.
refine(proj1(simple2_reads_dispatch op Kind main start s t ev rec bs pl rows n bo arr tx log builder msg fence first
Live Site Fetch M Fe Gap Lo _ Call)).
intros h y r Hit Eq Run Good.
destruct(Body h y r Hit Eq Run Good)as((_ & Old) & Ext).
exact(conj(Tables y Old)(Ext Rs)). }
set(Q:=fun y:state 64 F=>Inv y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y SF W)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(proj1(proj1(Body h y r Visit Eq Eval Good)))|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code s);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z (set_locals(locals s)z) eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t Fin).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z last Mz Dom Be Keys _ _ Qz).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Exec);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia.
Qed.
End Layout.
End Qz2706.

Module Qz2707.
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
Import Qz18a Qz2a0 Qz1d6c Qz1a55 Qz1a6b Qz1f17 Qz1d72 Qzd62 Qzdb Qz3 Qz1 Qzf0f Qzd91 Qz46 Qze5 Qzd8a Qz17 Qz13a3 Qz2e4 Qz50 Qz843 Qz684 Qz1a70 Qz5 Qz9fd Qz152 Qzda Qz162 Qze1d Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma warm_address_catalog {F}(head s t:state 64 F) ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before Low O After Init.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t (eq_trans EndFrame Inner)).
exact(beacon_warm_catalog head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr (n2w 1) rv Men
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init) Before Low O After (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_intror(conj High Fit)) eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma warm_after_catalog {F}(head s t:state 64 F) ev r hp addr c ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before Low O After Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u Inner).
exact(warm_address_catalog head en fin ev r hp addr rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit Before Low O After (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma bal_warm_catalog {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b c ck head buf cell dir floor packet stop:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros M(N & Ix & LF & LH)Addr C E Before Low O After Init.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t Ft).
exact(warm_after_catalog head en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
Before Low O After (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
Qed.
End Qz2707.

Module Qz2708.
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
Import Qz1d6c Qz2233 Qz1a55 Qz1a6b Qz2707 Qzd62 Qzdb Qz3 Qz1 Qzd91 Qz46 Qzd57 Qz17 Qz13a3 Qz2ff Qz31f Qz7e Qz1a70 Qz5 Qz9fd Qz100d Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_catalog (head h x z:state 64 F) cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
w2n log<=floor ->w2n log<=w2n arr+128 ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros M B At Here En Run Low Ord Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
exact(warm_address_catalog head y z ev a hp _ v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit) Before Low Ord ltac:(lia)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Old)).
Qed.
End Warm.
End Qz2708.

Module Qz2709.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz22b1 Qz2565 Qz2566 Qz24bb Qz250f Qz21b3 Qz225b Qz1a55 Qz242d Qz1a59 Qz2517 Qz1a6b Qz1f41 Qz109f Qzd62 Qz3 Qz1 Qz436 Qzd8a Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_getter_catalog input ctxt s0 k sys head cell dir floor packet stop (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->
log_packet_head o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.
intros Packet PL O BA Low SP Nib OriginHead Gx.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
destruct(destruct_common_rows o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold active_child;rewrite <-(f_equal (@globals 64 _) Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[LowKey|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first key I LowKey)|now left]. }
destruct(key_facts_of_lookup y bs tx key (proj2(proj2 I)) Mode)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(created_key_reads y bs tx msg fence first key
(created_key_keep x y _ _ _ _ _ _ (preserve_reservations_frame x y _ _ _ _ _ eq_refl) New)(proj2(proj2 I)))as(Tx & Bl).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior & (rn & State) & Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qz2709.

Module Qz270a.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz464 Qz1d6c Qz1cc4 Qz1efd Qz2565 Qz2566 Qz2233 Qz1f40 Qz21b3 Qz212e Qz1a55 Qz1a6b Qz1f41 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz46 Qzd8a Qz22 Qzd57 Qz1192 Qz17 Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz1830 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem alive_catalog input ctxt s0 k sys head cell dir floor packet stop (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
(exists ws item items,cache_placed o ws bs /\destruct_gap o bs pl bo tx log msg fence items item /\
floored_rows o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\
cache_prefix o ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
intros (ws & item & items & Placed & Gap & Seed & Prefix) PL O BA Low SP Nib OriginHead Init.
assert(Mid:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y).
{
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
exact(proj1(beacon_optional_joint input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first (n2w 0) address lo items target _
D M0 Sys At U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Init)
Rows PL Before After O BA Low SP Nib OriginHead Kp Kb eq_refl B ltac:(lia))). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y _ My);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem destruct_alive_catalog input ctxt s0 k sys head cell dir floor packet stop (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz7e.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->
log_packet_head o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq At Here En Run Old Packet PL O BA Low SP Nib OriginHead Init.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(alive_catalog input ctxt s0 k sys head cell dir floor packet stop y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Run
(destruct_common_rows o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold active_child;rewrite <-(f_equal (@globals 64 _) Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))
PL O BA Low SP Nib OriginHead (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Init)).
Qed.
End Qz270a.

Module Qz270b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz6b0 Qz162 Qz183 Qz67b Qz46 Qzdb.
Import Qz2525 Qz1a6b Qz11fa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz67b.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz9ec.
Import Qz9fd Qzd66.
Import Qze1d Qzd6b.

Import Qz1155.
Import Qze58 Qzefa Qze55.
Import Qz6b5.
Import Qzc30.
Import Qz115a.
Import Qz11fa Qz67b.
Import Qz17c2.
Import Qz1a68 Qzdea Qzd6c Qz1444 Qz1642.
Lemma layout_replay {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
replay_extension s t bs tx msg.
Proof.
intros Lay Pt Grow D B K Reads;split.
- refine(clear_reads_keep s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Grow D B Reads _).
intros a [I|[I|[I|(r & b & len & In & Peer & Seg & C)]]];apply K;
[now left|right;now left|right;right;now left|right;right;right;exists r,b,len;auto].
- pose proof Lay as(_ & _ & _ & _ & _ & _ & Fit & Top & _).
pose proof(w2n_lt hp).
intros i I;unfold gas_cell;apply K;right;right;left;unfold contained_word.
destruct I as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz270b.

Module Qz270c.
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
Import Qz1cb6 Qz1cba Qz2565 Qz2581 Qz221b Qz21e5 Qz2582 Qz2583 Qz2580 Qz20b9 Qz21b3 Qz24a3 Qz1f41 Qzd62 Qzdb Qz3 Qz2f5 Qz2a5 Qze5 Qz1b09 Qzd8a Qzd57 Qz11fa Qz17 Qz2ff Qz7e Qz1a51 Qz5 Qz67b Qz1d Qz162.
Import Qz46 Qz1a55 Qz1a5e Qz21e7 Qz13e7 Qz19a2 Qz1175 Qz19b1.
Import Qz270b Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Theorem emitter_catalog input ctxt s0 k head cell dir floor packet stop s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_emit_transfer_log)x ->
frame_record ev ->active_child s ev ->active_child x ev ->full_packet s ev rec ->
gas_cell s ev 88=panSem.Word l ->log_header_frame s x ev ->
w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
pending_reservations s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension x t bs tx msg.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run PL BO (Pair & (Warm & Fields) & Early).
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws & item & L & Placed & Gap & Seed & Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(transfer_log_frontier x t _ hp ret (or_introl eq_refl) Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(emitter_lookup_word input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After (proj1(proj1 Packet) ev E) (Pres (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))) Lay Cell Run). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;refine(emitter_older_word input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim ltac:(lia) _ Run).
refine(separated_vector_frame s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size SmallCap Heap.
pose proof(proj1(proj1 Packet) ev E l data cap Slot Data Size SmallCap Heap)as(Above & _);left;lia. }
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(layout_replay x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt (proj1 Span) Dom Byte LK)].
split.
- refine(beacon_lookup_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_accounts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
+ intros [].
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_stor") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
* exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_accts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x t _ (proj1 Mx) Run).
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Qz270c.

Module Qz270d.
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
Import Qz1d6c Qz2565 Qz2226 Qz2566 Qz2260 Qz257f Qz270c Qz1a55 Qz222b Qz21b3 Qz24c5 Qz242d Qz1a59 Qz1f41 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d.
Import Qz270b Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_catalog input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension x z bs tx msg.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(lreach_reached _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
refine((fun result=>conj(proj1 result)(replay_trans x y z bs tx msg (replay_frame x y bs tx msg eq_refl)(proj2 result)))
(emitter_catalog input ctxt initial k head cell dir floor packet stop s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0 (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ev Ex Packet Slot Header After Layout Good _
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old) Call PL BO (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
intros _ owns Rt;exact(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (proj1(Rel owns Rt))).
Qed.
End Qz270d.

Module Qz270e.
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
Import Qz1cba Qz2565 Qz2583 Qz21b1 Qz20b9 Qz21b3 Qz1f4f Qz1f41 Qz2157 Qzd62 Qz1f52 Qzd8a Qzd57 Qz260 Qz11fa Qz1b90 Qzd6c Qz1a51 Qzf0b Qz5 Qz67b Qz162.
Import Qzdb Qz46 Qz1a55 Qz1a5e Qz13e7 Qz19a2 Qz1175 Qz19b1 Qz17.
Import Qz270b Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

(* A call summary names the writable parts of the old packet.
   Fresh heap allocations need no individual frame lemmas. *)
Theorem packet_write_catalog {F} head cell dir floor packet stop(start s x t:state 64 F) ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(X:word 64->N->Prop) cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
active_child s ev ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
Step x ->heap_ptr_at x cursor ->heap_ptr_at t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->packet_allocations s ev base len /\w2n msg+176<=w2n base /\
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->mapped x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension x t bs tx msg.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame Mx PL BO (Pair & (Warm & Fields) & Early).
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws & item & L & Placed & Gap & Seed & Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(Hp & Align & Lim & BT & TF & FM & F4 & F5 & BG & TG & L1 & L2 & L3 & Gr & _).
assert(cursor=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs") ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts") ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,log_row_cell bs tx msg log ((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(lookup_layout_below x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold contained_word in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_ & Above & owns & Rt & O).
destruct A as[A|J];[|unfold contained_word in J;lia].
destruct(reserved_lookup_apart x bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;apply Frame;[lia|intros b k Seg;destruct(Owned b k Seg)as(_ & Above & _);left;lia]. }
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(layout_replay x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt (proj1 Span) Dom Byte LK)].
split.
- refine(beacon_lookup_transfer x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+ apply Keys;cbn;tauto.
+ intros [];apply Keys;cbn;tauto.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame x t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Qz270e.

Module Qz270f.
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
Import Qz221e Qz2264 Qz2563 Qz2565 Qz2226 Qz2566 Qz21b3 Qz270e Qz1a55 Qz1a59 Qz1f41 Qz101c Qz319 Qzdb Qz3 Qz2a5 Qz1afd Qz352 Qze5 Qz1b09 Qzd8a Qzd57 Qz1c2b Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b90 Qz1b0a Qz5 Qz657 Qz100d Qz152 Qzda Qz162 Qz1a2.
Import Qz270b Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem deletion_call_catalog {F} head cell dir floor packet stop (start s h x t:state 64 F) pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>destruct_layout_step s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->preserves_reservations s x bs tx msg fence first ->Q x ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension x t bs tx msg.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run PL BO Gx.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(setter_keeps_frontier (w2n cursor)y t _ My (ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment y t _ My (ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine((fun result=>conj(proj1 result)(replay_trans x y t bs tx msg (replay_frame x y bs tx msg eq_refl)(proj2 result)))
(packet_write_catalog head cell dir floor packet stop start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb (relocated_segment s ev) cursor top
Es After Layout Packet (layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Py Pt Al (conj More Cap) D Byte _ _ _ My PL BO (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_accounts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_stor") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bal_idx_accts") 10) (function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) y t _ (proj1 My) Run).
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(preserve_reservations_frame x y _ _ _ _ _ eq_refl owns (Pres owns Rt))Own).
- intros a Low Clear.
exact(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
(ex_intro _ cursor(conj Py Low)) Clear).
Qed.
End Qz270f.

Module Qz2710.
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
Import Qz1d6c Qz270f Qz1a55 Qz2261 Qz2565 Qz2226 Qz2260 Qz257f Qz222b Qz1a44 Qz21b3 Qz24c9 Qz24c5 Qz24c7 Qz242d Qz1a59 Qz24cd Qz1f41 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1181 Qz100d Qz1d.
Import Qz270b Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_deletion_catalog input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension x z bs tx msg.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good) ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rt) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(emit_relocation_step input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv A C))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s u ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).

pose proof(lreach_reached _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(saved_emitter input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s u y _ _ _ _ _ Pre (preserve_reservations_frame u y _ _ _ _ _ eq_refl)) R). }
destruct(readable_destruct_deletion_input input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(deletion_call_catalog head cell dir floor packet stop boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call PL BO Gx).
Qed.
End Qz2710.

Module Qz2711.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qz2701 Qze1d Qze55.
Import Qz6b5 Qzc30 Qz50 Qz994 Qzf17 Qz183.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.






Lemma block_mark_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall base off, (base=tx /\ (off=8 \/off=40)) \/ (base=msg /\ (off=152 \/off=160)) ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r.
Proof.
intros R M Run base off Peer.
pose proof R as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Bl & _).
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ os account_index_table Bl Mem)as(pre0 & item0 & post0 & _ & (Slot & _)).
destruct(returning_block_mark s t bs _ ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R)
as(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & Bs & Ts & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member en bs _ old account_index_table Block Mem)as(pre & item & post & Eo & ((_ & Cell) & _)).
unfold gas_cell in Cell;rewrite(f_equal (@memory _ _) Entry:memory en=memory s)in Cell.
pose proof(proj2 Slot)as Field;unfold gas_cell in Field;rewrite Field in Cell;injection Cell as Id.
unfold has_word in T;rewrite Id in T.
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group item It)as(Ready & Away).
pose proof(reusable_set_segment en fin hp item key (n2w 1) rv Ready H Lim Me T K V Body)as W.
assert(Keep:forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a).
{ intros b len a Own C;destruct(Bounds b len Own)as(L & Size & End).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<- (f_equal (@memory _ _) Entry:memory en=memory s).
exact(W b len a L Size End (proj1(apart_as_segments _ _)Away b len Own)C). }
split.
- unfold gas_cell;destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
+ apply(Keep tx 72);[left;right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep tx 72);[left;right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- intros floor r S Tr.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(truncate_row_segments s t floor r Tr D B).
assert(Bind:gas_cell en base off=Word(table_address r)).
{ unfold gas_cell;rewrite(f_equal (@memory _ _) Entry:memory en=memory s);exact S. }
assert(Side:List.In r fresh \/List.In r warm).
{
(* Obtain membership on the selected side before using NoDup. *)
assert(Side:exists spec items,
(items=fresh \/items=warm) /\record_offset spec=off /\
exists specs,List.In spec specs /\List.Forall2(represents_block_row en base)specs items).
{ destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
- exists(Build_record_table 8 20 24 32),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[now left|exact Tx]]].
- exists(Build_record_table 40 52 56 8),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[cbn;auto 10|exact Tx]]].
- exists(Build_record_table 152 20 24 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[now left|exact Warm]]].
- exists(Build_record_table 160 52 56 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[right;now left|exact Warm]]]. }
destruct Side as(sp & items & Which & Off & specs & Member & Rows).
destruct(row_binding_member _ _ _ _ sp Rows Member)as(p & q & rest & E & ((_ & Read) & _)).
assert(I:List.In q fresh \/List.In q warm)by(destruct Which as[->| ->];[left|right];rewrite E;apply in_elt).
assert(Iq:List.In q((old++fresh)++warm))by(destruct I;apply in_or_app;[left;apply in_or_app;auto|auto]).
rewrite Off,Bind in Read;injection Read as Eq.
rewrite(reusable_address_unique en floor hp r q (proj1(truncate_row_frame s en _ _ Entry Tr)) (proj1(proj1 Group q Iq)) Eq);exact I. }
assert(Ir:List.In r((old++fresh)++warm))by(destruct Side;apply in_or_app;[left;apply in_or_app;auto|auto]).
assert(Ne:table_address item<>table_address r).
{ intro Same.
assert(Cut:(old++fresh)++warm=pre++item::(post++fresh++warm))by(rewrite Eo;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh++warm))(table_address item) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto. }
intros b len x Seg C.
destruct(proj1(proj1 Group r Ir))as(L & _ & St & Rep).
destruct(reusable_table_contents_segments en hp _ _ _ _ Rep L St b len Seg)as(Low & Size & End).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<- (f_equal (@memory _ _) Entry:memory en=memory s).
exact(W b len x Low Size End (proj1(apart_as_segments _ _)(proj2 Group item r It Ir Ne)b len Seg)C).
Qed.
End Qz2711.

Module Qz2712.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qz2701 Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.





(* Journal writers update one transaction table. Its siblings need the
   original node words even if insertion relocates the destination. *)
Lemma other_mutation_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
forall base off,read_peer bs tx msg base off ->(off=8 \/off=40 ->record_offset sp<>off) ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Sp Field M T Body.
destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s /\be t=be s /\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
contained_word b len a ->memory t a=memory s a).
{ destruct Body as[(key & value & K & V & Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:apart_from (fun x n=>x=b /\n=len) item).
{ intros x nn c k (-> & ->);apply Apart. }
exact(reusable_set_segment s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(apart_as_segments _ _)A b len (conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(runtime_delete_writes s t item hp ret Ready(proj1 M)T Run).
intros(c & k & Seg & C);pose proof(Apart c k Seg);unfold contained_word,segment_apart in *;lia. }
destruct Effect as(D & B & Keep).
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>proj2(proj1 Group item In)b len c k Ob) Cell). }

intros base off P Apart;split.
- unfold gas_cell;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+ apply(Owned bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(truncate_row_segments s t h r Tr D B).
pose proof(peer_location s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Ne:table_address item<>table_address r).
{ destruct Loc as[Old|[(Fresh & spec & Member & E & ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address rest0)(table_address item) Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ rewrite E;apply Apart;destruct P as[(Q & _)|[(_ & A)|(Q & _)]];try rewrite Q in *;lia. }
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
apply(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address(old++pre0))(map table_address(rest0++warm))(table_address item) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma nonread_mutation_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp<>8 ->record_offset sp<>40 ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
read_peers s t bs tx msg.
Proof.
intros R Sp Not8 Not40 Field M T Body base off Peer.
refine(other_mutation_peers s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp Field M T Body base off Peer _).
intros [->| ->];assumption.
Qed.

Lemma transient_mutation_peers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp=64 ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
read_peers s t bs tx msg.
Proof.
intros R _ Sp Off.
exact(nonread_mutation_peers s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp ltac:(lia) ltac:(lia)).
Qed.
End Qz2712.

Module Qz2713.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qzc30 Qz50 Qz6b5 Qze1d Qze55.
Import Qz2701 Qz2702 Qz11d3 Qz183 Qz843.
Import Qz1a68 Qz17c2.
Import Qz2711 Qz24a0 Qz248f.
Import Qz2704.
Import Qz2712 Qz993 Qz1159 Qz1170 Qz1aa4 Qzf17.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma account_mark_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
pinned_reads origin s bs tx msg ->
(RM t /\pinned_reads origin t bs tx msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run (Reads & Pins).
assert(Post:RM t /\linked_account_reads t tx /\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A & Hi & Fit)|Heap].
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt & At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt & At).
split;[exact Rt|destruct phase].
+ split;[|intro E;right;exact At]. destruct At as(h & r & H & S & Tr & W & _);exists h,r;auto.
+ split;[exact At|discriminate]. }
destruct Post as(R & PostIndex & Repeat).
refine(conj(conj R _) Repeat).
pose proof R0 as(h0 & os & fs & ws & H0 & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx0 & _).
destruct(row_binding_member s tx tx_rows fs (Build_record_table 8 20 24 32) Tx0 (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) TG Slot K Run)
as(en & fin & rv & Tab & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 8=Word(table_address item)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address item));rewrite Entry;exact(proj2 Slot). }
pose proof(other_mutation_peers en fin bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) _ rv
(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first Entry R0) (or_introl eq_refl)
Cell Me Tab (or_introl(ex_intro _ addr(ex_intro _ (n2w 1)(conj Key(conj V Body))))))as Keep.
assert(P:forall base off,read_peer bs tx msg base off ->off<>8 ->
gas_cell t base off=gas_cell s base off /\
forall h r,gas_cell s base off=Word(table_address r) ->truncate_row s h r ->truncate_row t h r).
{ intros base off Kind N.
destruct(read_peers_frame s en bs tx msg Entry base off Kind)as(E & A).
destruct(Keep base off Kind ltac:(cbn[record_offset];intros;lia))as(B & C).
destruct(read_peers_frame fin t bs tx msg Exit base off Kind)as(D & F0).
split;[now rewrite D,B,E|].
intros h r Sl Tr;apply(F0 h r);[now rewrite B,E|apply(C h r);[now rewrite E|exact(A h r Sl Tr)]]. }
split.
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct Reads as
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,read_peer bs tx msg base off ->off<>8 ->
gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
gas_cell t base off=Word(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind Ne Sl Tr.
destruct(P base off Kind Ne)as(E & Transfer).
pose proof(Transfer h r Sl Tr)as Post.
rewrite <-E in Sl.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Sl Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Sl(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->linked_slot s msg off ->linked_slot t msg off).
{ intros off Km L stop Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Sl & Tr);exists r;exact(Move msg off h0 r (or_intror(or_intror(conj eq_refl Km))) ltac:(destruct Km;lia) Sl Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 7) ltac:(lia) (proj2 Sc) Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ exact PostIndex.
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) ltac:(lia) (proj2 Sb) Rb)as(S & T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off (or_intror(or_intror(conj eq_refl I))) ltac:(destruct I;lia)));exact(Pins off I).
Qed.
End Qz2713.

Module Qz2714.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qzc30 Qz50 Qz6b5 Qze1d Qze55.
Import Qz2701 Qz2702 Qz11d3 Qz183 Qz843.
Import Qz1a68 Qz17c2.
Import Qz2711 Qz24a0 Qz248f.
Import Qz2704.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma block_mark_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
readable_block s bs addr ->mapped s ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros R0 R Ready M K Run (Reads & Pins).
pose proof(block_mark_peers s t bs pl rows n bo arr tx log builder msg fence first ret R0 M Run)as P.
split.
{ pose proof(readable_original_mark_index s t bs pl rows n bo arr tx log builder msg fence first addr ret R0 Ready M K Run)as PostIndex.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
pose proof R0 as(h0 & _ & _ & _ & H0 & _).
destruct Reads as
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,((base=tx /\ (off=8 \/off=40)) \/ (base=msg /\ (off=152 \/off=160))) ->
gas_cell s base off=Word(table_address r) ->truncate_row s h r ->
gas_cell t base off=Word(table_address r) /\truncate_row t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(peer_location t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group (or_intror Kind) Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->linked_slot s msg off ->linked_slot t msg off).
{ intros off Km L stop Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Slot & Tr);exists r;exact(Move msg off h0 r (or_intror(conj eq_refl Km)) Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(auto 6) (proj2 Sc) Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ destruct(Move tx 8 ha a ltac:(auto 6) (proj2 Sa) Ra)as(S & T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+ exact PostIndex.
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off (or_intror(conj eq_refl I))));exact(Pins off I).
Qed.
End Qz2714.

Module Qz2715.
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
Import Qz993 Qz2a0 Qz2238 Qz9b7 Qzd62 Qz116e Qz1158 Qze93 Qzcfa Qz50.
Import Qz1cb5 Qz2185 Qz2237 Qz1f42 Qz1175 Qz3 Qz1 Qz436 Qz1a85 Qz22 Qzd57 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz1a3 Qzdea Qzd6c Qz1183 Qz5 Qz1d.
Import Qz2713 Qz2714 Qz2704 Qz2702 Qz1ef9 Qzefa Qz248f Qzf17.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>pinned_reads origin x bs tx msg).
Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t /\Pin t.

Lemma pinned_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(pinned_frame origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(pinned_frame origin s mark bs tx msg Entry Init)as Pm.
assert(Ready:readable_block mark bs key).
{ pose proof(proj1(proj2(proj1 Pm)))as Reads.
pose proof Tm as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target mark bs key hp H Al (account_block_key_frame_k s mark bs key Entry Phase))
as(tab & Slot & h & r & Ph & Addr0 & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique mark h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
}
pose proof(block_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Tz Ready Mm Key Write Pm)as Pz.
destruct(Witness before done_ ret AtWitness (runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read (pinned_frame origin marked before bs tx msg Next Pz))as(_ & End).
exact(pinned_frame origin done_ t bs tx msg Exit End).
Qed.

Lemma pinned_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_reads origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A & PhaseU).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(pinned_frame origin u t bs tx msg Same (proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM (pinned_frame origin u mark bs tx msg Entry (proj2 A)))as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(pinned_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read (proj2 C))as D.
exact(pinned_frame origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem located_optional_reads origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(pinned_optional bs pl rows n bo arr tx log builder msg fence first origin
(function_body guestFn_get_account_optional) s Ms _ s t key ret (reached_root _ _) RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep)) Dom I).
Qed.
End Qz2715.

Module Qz2716.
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
Import Qz464 Qz2715 Qz2704 Qz2701 Qz2275 Qz2222 Qz3 Qz1 Qz436 Qz22 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz1a3 Qz1161 Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Theorem alive_pinned_reads origin input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin en bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:relocation_step en y bs tx msg fence first).
{ refine(relocation_trans en x y bs tx msg fence first (relocation_frame en x _ _ _ _ _ eq_refl) _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(optional_relocation input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P B ltac:(lia) Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(account_block_key_frame_k en x bs key eq_refl Kb) eq_refl
(runtime_tables_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
intros Pins.
pose proof(proj1(Mid _ RM))as Ry.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(located_optional_reads origin input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P B ltac:(lia) Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(account_block_key_frame_k en x bs key eq_refl Kb) eq_refl
(runtime_tables_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)
(pinned_frame origin en x bs tx msg eq_refl Pins))as Py.
lazymatch goal with |- pinned_reads _ ?fin _ _ _ =>
exact(pinned_peers origin y fin bs pl rows n bo arr tx log builder msg fence first Ry
(runtime_tables_data y fin bs pl rows n bo arr tx log builder msg fence first Ry Data Dom Byte)
(read_peers_same y fin bs tx msg (f_equal fst Data) Dom Byte) Dom Py) end.
Qed.
End Qz2716.

Module Qz2717.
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
Import Qzd6b Qz21e4 Qzdb Qz3 Qz1 Qz171d Qz46 Qzd57 Qzdd9 Qz17 Qzefa Qzdeb Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Import Qzc30 Qz50 Qz6b5 Qze1d Qze55.
Import Qz2701 Qz2702 Qz11d3 Qz183 Qz843.
Import Qz1a68 Qz17c2.
Import Qz9f7 Qz11a1 Qz177a Qz679 Qz11fa.
Import Qz2704.
Import Qz1a77 Qz251c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma query_set_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->truncate_row s hp r ->
read_query hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros (H & Al & Lim & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Gr & _ & Bnd) IrG Tr RQ M T K V Run
(((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak) & Pins).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
set(G:=(old++fresh)++warm)in *.
destruct(query_owner_reloc s t r hp key value ret Tr H Al Lim RQ M T K V Run)as(stop & r' & Pt & At' & Span & Ea & Eb & Es & Tr' & ApT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Rq:forall q,List.In q G ->forall segbase k,instance_segments q segbase k ->88<=w2n segbase /\24<=k /\w2n segbase+k<=w2n hp).
{ intros q I segbase k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide segbase k Sg). }
assert(SF:forall segb len x,88<=w2n segb ->24<=len ->w2n segb+len<=w2n hp ->apart_from(fun segbase k=>segbase=segb /\k=len)r ->contained_word segb len x ->memory t x=memory s x).
{ intros segb len x B1 B2 B3 Ap C.
exact(reusable_set_segment s t hp r key value ret(proj1 Tr)H Lim M T K V Run segb len x B1 B2 B3(proj1(apart_as_segments _ _)Ap segb len(conj eq_refl eq_refl))C). }
assert(OwnK:forall segb len x,owns segb len ->contained_word segb len x ->memory t x=memory s x).
{ intros segb len x Ow C;destruct(Bnd segb len Ow)as(B1 & B2 & B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2(proj1 Gr r IrG)segb len c0 k0 Ow Sr). }
assert(RowK:forall q segb len x,List.In q G ->table_address q<>table_address r ->instance_segments q segb len ->contained_word segb len x ->memory t x=memory s x).
{ intros q segb len x Iq Nq Sg C;destruct(Rq q Iq segb len Sg)as(B1 & B2 & B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2 Gr r q IrG Iq(fun E0=>Nq(eq_sym E0))segb len c0 k0 Sg Sr). }
split.
2:{ intros off I;rewrite <-(Pins off I);unfold gas_cell;apply(OwnK fence(w2n first-w2n fence));[right;auto|].
unfold contained_word;destruct I as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall base off h q,read_peer bs tx msg base off ->
gas_cell s base off=Word(table_address q) ->truncate_row s h q ->
exists z,gas_cell t base off=Word(table_address z) /\truncate_row t stop z /\
table_address z=table_address q /\table_bytes z=table_bytes q).
{ intros base off h q Kind Slot Row.
assert(Cell:gas_cell t base off=gas_cell s base off).
{ unfold gas_cell;pose proof(w2n_lt hp);destruct Kind as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
- apply(OwnK bs 80);[left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
pose proof(peer_location s bs tx msg old fresh warm base off h q hp _ Bl Tx W Gr Kind Slot Row)as Loc.
assert(Iq:List.In q G).
{ destruct Loc as[J|[(J & _)|J]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
destruct(classic(table_address q=table_address r))as[E|Ne].
- assert(q=r)by exact(reusable_address_unique s h hp q r (proj1 Row)(proj1 Tr)E).
subst q;exists r';rewrite Cell,Slot,Ea;auto.
- exists q;split;[now rewrite Cell|split;[|auto]].
apply(truncate_row_raise_bound t hp stop q);[|exact(proj1 Span)].
apply(truncate_row_segments s t hp q (conj (proj1(proj1 Gr q Iq))(proj2 Row)) Dom Byt).
intros x len y Seg C;exact(RowK q x len y Iq Ne Seg C). }
assert(Link:forall off,read_peer bs tx msg msg off ->linked_slot s msg off ->linked_slot t msg off).
{ intros off Kind L top Ptr;unfold heap_ptr_at in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as <-.
destruct(L hp H)as(z & Slot & R);destruct(Move msg off hp z Kind Slot R)as(q & S & P & _);exists q;auto. }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold read_peer;auto 6) (proj2 Sc) Rc)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|split;[exact P|]]].
rewrite D,E;exact Wc.
- split.
+ destruct(Move tx 8 ha a ltac:(unfold read_peer;auto 6) (proj2 Sa) Ra)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|split;[exact P|]]].
rewrite D;exact Wa.
+ destruct(Move bs 72 hb b ltac:(unfold read_peer;auto 6) (proj2 Sb) Rb)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|split;[exact P|]]].
rewrite D;exact Wb.
- apply Link;[unfold read_peer;auto 6|exact Aa].
- apply Link;[unfold read_peer;auto 6|exact Ak].
Qed.

Lemma resident_set_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->truncate_row s hp r ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros Lay Member Tr Key.
exact(query_set_reads origin s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret
Lay Member Tr (or_intror Key)).
Qed.
End Qz2717.

Module Qz2718.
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
Import Qzd6b Qz1d6c Qz2222 Qz1a59 Qz2231 Qz1f16 Qzd62 Qzdb Qz3 Qz1 Qzd91 Qz46 Qz17 Qz13a3 Qz1aa7 Qz50 Qz18bb Qz1a70 Qz5 Qz9fd Qz162 Qze1d Qz4b.
Import Qz2701 Qz2704 Qz2717 Qzd6c Qz16f6.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.



Lemma destruct_warm_reads {F}(origin s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b rv:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(warm_address_event s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(pinned_frame origin s t bs tx msg Frame).
- intros Pins;apply(pinned_frame origin fin t bs tx msg End).
assert(Me:mapped entry)by(change(mapped(state_frame entry));rewrite Start;exact M).
assert(Pe:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Start;exact Hp).
assert(Slot:gas_cell entry msg 152=Word(table_address a))by(change(gas_cell(state_frame entry)msg 152=Word(table_address a));rewrite Start;exact S152).
pose proof(truncate_row_data s entry hp a (f_equal (@memory 64 _)Start)(f_equal (@memaddrs 64 _)Start)(f_equal (@be 64 _)Start) Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+table_bytes a<=dimword 64)by(now rewrite Bytes).
assert(Rt:runtime_message_tables entry bs pl rows n bo arr tx log builder msg fence first)
by(exact(rt_same s entry _ _ _ _ _ _ _ _ _ _ _ _ RM (f_equal (@memory 64 _)Start)(f_equal (@globals 64 _)Start)(f_equal (@memaddrs 64 _)Start)(f_equal (@be 64 _)Start))).
destruct Rt as(h & u & v & w & L).
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Gr & _).
unfold heap_ptr_at in Pe,H;rewrite Pe in H;injection H as <-.
refine(query_set_reads origin entry fin bs pl rows n bo arr tx log builder msg fence first hp u v w a _ _ ret L _ Re
(or_introl(conj Hi Width)) Me T K V SetCall (pinned_frame origin s entry bs tx msg Start Pins)).
destruct(peer_location entry bs tx msg u v w msg 152 hp a hp _ Bl Tx W Gr
(or_intror(or_intror(conj eq_refl(or_introl eq_refl)))) Slot Re)as[I|[(I & _)|I]];
apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
Qed.
End Qz2718.

Module Qz2719.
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
Import Qz993 Qz2238 Qz2333 Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz2ff Qz60f Qz7e Qz2041 Qz1a3 Qzd6c Qz1183 Qz5 Qz9fd Qz1d Qz6b0 Qzd66 Qz889.
Import Qzdb Qz162 Qz2701 Qz2702 Qz2714 Qz2704 Qz2717 Qzf17 Qz50 Qzdea Qz171d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_optional_reads origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
pinned_reads origin s bs tx msg ->pinned_reads origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (fun x=>pinned_reads origin x bs tx msg) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(pinned_frame origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _).
pose proof Kx as(_ & item & _ & Slot & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address item)addr (proj1 Mx) TG Slot A Mark)
as(en & fin & ret0 & Tab & Key & V & Entry & Body & Exit).
destruct(runtime_msg_state_frame x en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp & old & fresh & warm & Lay).
destruct(table_resident_key_frame x en tx 8 20 addr Entry Kx)as(h & q & H & Sq & Tr & Wq & Q).
pose proof Lay as(Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Wa & Gr & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
pose proof(proj2 Sq)as Fld;change(gas_cell(state_frame en)tx 8=Word(table_address q))in Fld.
rewrite Entry in Fld;change(gas_cell x tx 8=Word(table_address q))in Fld.
rewrite(proj2 Slot)in Fld;injection Fld as Same;rewrite Same in Tab.
apply(pinned_frame origin fin y bs tx msg Exit).
refine(resident_set_reads origin en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm q addr (n2w 1) ret0
Lay _ Tr Q _ Tab Key V Body (pinned_frame origin x en bs tx msg Entry I)).
+ pose proof(peer_location en bs tx msg old fresh warm tx 8 hp q hp _ Bl Tx Wa Gr
(or_intror(or_introl(conj eq_refl(or_introl eq_refl)))) (proj2 Sq) Tr)as L.
destruct L as[L|[(L & _)|L]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
+ change(mapped(state_frame en));now rewrite Entry.
- intros x y addr v R T Mx (hp & q & H & Sq & Tr & Wq & Q) A Mark I.
refine(block_mark_reads origin x y bs pl rows n bo arr tx log builder msg fence first addr v R T _ Mx A Mark I).
exists hp,q;exact(conj H(conj Sq(conj Tr(conj Wq(or_intror Q))))).
- intros x y rv AtW Rm Read I.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(pinned_peers origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep)) Dom I).
Qed.
End Qz2719.

Module Qz271a.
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
Import Qz1cb5 Qz22b1 Qz2715 Qz225b Qz2702 Qz2704 Qz242d Qz2275 Qz2222 Qz24be Qz2719 Qz3 Qz1 Qz436 Qz1192 Qz946 Qz60f Qz7e Qz1a3 Qzdea Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem getter_pinned_reads (origin:S) input ctxt initial k (s t:S) key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot getter s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")key ->readable_key bs tx msg fence first s key ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
pinned_reads origin s bs tx msg ->Tables t /\pinned_reads origin t bs tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time Pins.
set(R:=fun u:S=>Tables u /\pinned_reads origin u bs tx msg).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I Pins) _ _ _ _ Call).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(pinned_frame origin u w bs tx msg Frame Read)).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
split;[exact Post|].
exact(pinned_peers origin u w bs pl rows n bo arr tx log builder msg fence first Live Post
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first u w hp Live Post Before Dom Byte
(fun a _=>Keep a))) Dom Read).
- intros en last rv At Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(proj1 Read)as(Cache & Ix & _).
destruct Key as[Key|Created].
+ assert(Mode:lookup_key en bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix)) Low)|now left]. }
destruct(key_facts_of_lookup en bs tx key Ix Mode)as(Tx & Bl).
split.
* exact(proj1(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L _ L)).
* exact(located_optional_reads origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L Read).
+ destruct(created_key_reads en bs tx msg fence first key
(created_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(relocation_frame s en bs tx msg fence first Fr X V)) Created)
Ix)as(Tx & Bl).
split.
* exact(proj1(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L _ L)).
* exact(resident_optional_reads origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Tx Bl (Ad key Addr) L Read).
Qed.
End Qz271a.

Module Qz271b.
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
Import extra.
Import alignment.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz2716 Qz2233 Qz2437 Qz24bb Qz2718 Qz271a Qz2704 Qz242d Qz1a59 Qz109f Qzd62 Qz3 Qz1 Qz436 Qz46 Qz1192 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Section WarmRead.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Lemma destruct_warm_pin origin (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->pinned_reads origin x bs tx msg ->pinned_reads origin z bs tx msg.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(destruct_warm_reads origin y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
End WarmRead.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem destruct_alive_pin origin input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz7e.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->pinned_reads origin x bs tx msg ->pinned_reads origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B At Here En Run Bound Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup y bs tx (ev+n2w 240)%w (proj2(proj2 I))(or_introl(conj Hi Fit)))as(Tx & Bl).
exact(alive_pinned_reads origin input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) U P Run Bound Sponge _
Tx Bl eq_refl (proj1 I) (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
Theorem destruct_getter_pin origin input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->pinned_reads origin x bs tx msg ->pinned_reads origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B Eq Loc Order At Here En Run Bound Old.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.
exact(proj2(getter_pinned_reads origin input ctxt s0 k y z key lower bs pl rows n bo arr tx log builder msg fence first v
D (reached_trans _ _ _ _ _ _ Sys Path) U P (proj1 I) A
(readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) Key)
Sponge Run Bound (pinned_frame origin x y bs tx msg eq_refl Old))).
Qed.
End Qz271b.

Module Qz271c.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz2564 Qz2567 Qz2568 Qz2566 Qz2569 Qz242d Qz1f41 Qzd62 Qz3 Qz13d6 Qz436 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz5 Qz100d Qz1d.
Import Qz257e Qz1f42 Qz1a44.
Import Qz2565.
Import Qz2585 Qz21b3.
Import Qz2588.
Import Qz2706 Qz2708 Qz2709 Qz270a Qz1a55 Qz1830.
Import Qz270d Qz2710.
Import Qz271b Qz1a6b Qz2704.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Context (head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Definition destruct_move_site sys lower:Prop:=
forall h site args x body ls rt v z,
reached (function_body guestFn_process_unchecked_system_transaction)sys opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site (strlit "move_ether") args ->G x ->Step x ->
Qz7e.entry_call x (strlit "move_ether") args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->G z /\replay_extension x z bs tx msg.

Theorem destruct_catalog_preserved input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
head_orders msg tx s ->remaining_links s tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G s ->destruct_move_site sys lower ->G t /\replay_extension s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run PL O BA Low SP Nib OriginHead FP FB Gs Mut.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(destruct_catalog_flow s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After head cell dir floor packet stop main sys t lower ev rec
M (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Time _ _ Gs Run).
2:{ intros x Old.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet (proj1(proj1 St)))
as(ws & item & items & Placed & Gap0 & Seed & Prefix).
destruct(Old ws item items Placed Gap0 Seed Prefix)as(_ & _ & _ & _ & hp & o & f & w & Lay & _).
exists hp,o,f,w;exact Lay. }
intros h site f args x body ls rt v z Hit Eq Name At Here (Gx & Old) En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
assert(Post:G z /\replay_extension x z bs tx msg).
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- split.
2:{ intros R;exact(destruct_warm_pin s bs pl rows n bo arr tx log buf msg fence first x h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call (conj R(fun _ _=>eq_refl))). }
exact(destruct_warm_catalog s bs pl rows n bo arr tx log buf msg fence first Before After head h x z cell dir floor packet stop
root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low ltac:(lia) Gx).
- split.
2:{ intros R;exact(destruct_alive_pin x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(destruct_alive_catalog input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq At Here En Call Old Packet PL O BA Low SP Nib OriginHead Gx).
- split.
2:{ intros R;exact(destruct_getter_pin x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh Eq Loc Order At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(destruct_getter_catalog input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old Packet PL O BA Low SP Nib OriginHead Gx).
- exact(Mut h site args x body ls rt v z Hit Eq At Here Gx Old En Call Bound).
- exact(destruct_emit_catalog input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx).
- exact(destruct_deletion_catalog input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx). }
split;[split;[exact(proj1 Post)|]|exact(proj2 Post)].
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruct_warm_layout s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(destruct_alive_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(destruct_getter_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(destruct_move_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_emit_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_deletion_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qz271c.

Module Qz271d.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzd6b Qz1ef0 Qz1cc4 Qz22b1 Qz2186 Qz242d Qz253a Qz253b Qz6b5 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz22 Qzd57 Qz1192 Qz183 Qz17 Qzc30 Qz60f Qzd63 Qz7e Qz12f9 Qz115a Qzefa Qz1a3 Qz116a Qzd6c Qz5 Qz1181 Qz9fd Qz1d Qz6b0 Qz162 Qzd66 Qz889 Qze1d.
Import Qz257a Qz1a55 Qz250f Qz2517 Qz1830.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Theorem transfer_getter_catalog input ctxt s0 k head cell dir floor packet stop sys y z v lower bs pl rows n bo arr tx log buf address msg fence first lo items key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables y bs pl rows n bo arr tx log builder msg fence first ->
has_word y(strlit "addr")key ->readable_key bs tx msg fence first y key ->
R y ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder R Sys Path U P Run Bound Sponge Before After (Tables & Ix & _) A Key Rows PL O BA Low SP Nib OriginHead Gy.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct Key as[Sep|New].
- assert(Mode:lookup_key y bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key (conj Tables Ix) Small)|now left]. }
destruct(key_facts_of_lookup y bs tx key Ix Mode)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(created_key_reads y bs tx msg fence first key New Ix)as(Tx & Bl).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior & (rn & State) & Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qz271d.

Module Qz271e.
Import Qz9e3 Qz891.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qz1cc4 Qz2223 Qz226f Qz221e Qz24bf Qz22b1 Qz24c1 Qz2578 Qz2579 Qz2564 Qz2420 Qz2566 Qz2345 Qz21b1 Qz242d Qz221d Qz2275 Qz2222 Qz1a59 Qz1f41 Qz257a Qz257c Qz2272 Qz2157 Qzd62 Qz3 Qz1eb6 Qz1 Qz12c7 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz12f9 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz18f4 Qz1eb8 Qz1ec3.
Import Qz2565.
Import Qz51 Qzd8a Qz1a55 Qz271d Qz270e Qz21b3 Qz1a6b Qz1830 Qz13e7 Qzdb.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qz1a6b Qz2701 Qz2704 Qz2702 Qz271a Qzdea Qzd6c Qz50.

Lemma replay_from_peers {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first ->
read_peers x y bs tx msg ->memaddrs y=memaddrs x ->replay_extension x y bs tx msg.
Proof.
intros Rx Ry Peers D R.
exact(pinned_peers x x y bs pl rows n bo arr tx log builder msg fence first Rx Ry Peers D (conj R(fun _ _=>eq_refl))).
Qed.

Theorem transfer_catalog head cell dir floor packet stop ev input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->Step en ->R en ->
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
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
active_child origin ev ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G en ->
(forall u last rv key,reached move en (function_body guestFn_modify_state_commit)u ->
Step u ->R u ->G u ->has_word u(strlit "addr")key ->readable_key bs tx msg fence first u key ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return rv),last) ->G last /\replay_extension u last bs tx msg) ->
G fin /\replay_extension en fin bs tx msg.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap G Ev Packet PL O BA LowFloor SP Nib OriginHead FP FB Ge Commit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(Q:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->
memaddrs y=memaddrs x ->be y=be x ->G y).
assert(LiftG:forall x,mapped x ->G x ->Q x).
{ intros x Mx Gx y Same Dom Byte.
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte _ _ _ Gx).
- intros;now rewrite(f_equal snd Same:globals y=globals x).
- now rewrite(f_equal snd Same:globals y=globals x).
- intros;now rewrite(f_equal fst Same:memory y=memory x). }
set(P:=fun x=>replay_extension en x bs tx msg /\ Q x /\ Step x /\ R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qz1cc4.cache_prefix origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qz12f9.witness_cache_after_workspaces start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin ->G fin /\replay_extension en fin bs tx msg)by(intros (E & Qf & _);exact(conj(Qf fin eq_refl eq_refl eq_refl)E)).
apply Done.
apply(transfer_heap_keys en fin P value M (conj (replay_frame en en bs tx msg eq_refl)(conj (LiftG _ M Ge)(conj Initial(conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl))))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Replay & Qx & Old & Tables & Word);split.
{ refine(replay_trans en x y bs tx msg Replay _).
exact(replay_from_peers x y bs pl rows n bo arr tx log builder msg fence first (proj1 Tables)
(proj1(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables))
(read_peers_same x y bs tx msg (f_equal fst Same) Domain Byte) Domain). }
split.
{ intros z A B C;exact(Qx z (eq_trans A Same)(eq_trans B Domain)(eq_trans C Byte)). }
split.
{ apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x (_ & _ & _ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My (Replay & Qx & Old & (Tables & Idx & Floor & Links) & Word) Frame Upper Keys;split.
{ pose proof(runtime_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Frame)as Post.
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(replay_trans en x y bs tx msg Replay
(replay_from_peers x y bs pl rows n bo arr tx log builder msg fence first Tables Post
(proj2(peers_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Tables Post Ptr Dom Byte
(fun a _=>Below a))) Dom)). }
split.
{ apply(LiftG _ My).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
refine(proj1(packet_write_catalog head cell dir floor packet stop start origin x y ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(fun _ _=>False) hp top Ev After Layout Packet Old Ptr Pt Al Span Dom Byte _ _ _ Mx FP FB (Qx x eq_refl eq_refl eq_refl))).
- intros name Hit;apply Keys;destruct Hit as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros b len Bad;contradiction.
- intros a Small _;exact(Below a Small). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte (fun a _=>Below a) Upper)
Sponge (proj1(Work ws item Prefix)) Before After Rows Cache). }
split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(transfer_trans en x y bs tx msg fence first Word (conj _ (relocation_heap x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(covered_frame x y tx msg hp top Ptr Pt (proj1 Span)
Dom Byte (marked_links x tx Links) _).
exact(record_frame_heap x y bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
Ptr Dom Byte (fun a _=>Early a)).
- intros site args Here x body ls rt r y At (Replay & Qx & Old & Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\transfer_step z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(covered_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(getter_relocation input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(created_getter_transfer input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ refine(replay_trans en x y bs tx msg Replay _).
intros Rx.
exact(proj2(getter_pinned_reads x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved (proj1 Tz) Addr Safe Sponge Run Time
(pinned_frame x x z bs tx msg eq_refl (conj Rx(fun _ _=>eq_refl))))). }
split.
{ pose proof(path_mapped _ _ _ _ Map Visit)as Mz.
apply(LiftG _ (mapped_preserved _ _ _ _ Run Mz)).
destruct(destruct_common_rows origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws & item & items & Placed & Gap & Seed & Prefix).
exact(transfer_getter_catalog input ctxt initial k head cell dir floor packet stop sys z y v lower bs pl rows n bo arr tx log buf address msg fence first lo items key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time Sponge Before After Tz Addr Safe
(proj1(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item items Placed Gap Seed Prefix)) PL O BA LowFloor SP Nib OriginHead (Qx z eq_refl eq_refl eq_refl)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(transfer_getter_layout input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys (reached_trans _ _ _ _ _ _ FromSys Seen) Releases Saved Run Time (Work ws item Prefix) Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(transfer_trans en x y bs tx msg fence first Word
(transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen (Replay & Qu & Old & Ready & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K)]. }
destruct(readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
assert(Addr:exists key,has_word u(strlit "addr")key /\readable_key bs tx msg fence first u key).
{ destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(created_key_keep en u _ _ _ _ _ _ (fun X V=>proj1(proj2 Word X V)) K0)]. }
destruct Addr as(key & A & Read).
pose proof(path_mapped _ _ _ _ M Seen)as Mu.
destruct(Commit u last rv key Seen Old Ready (Qu u eq_refl eq_refl eq_refl) A Read Run)as(Gl & Repl).
split;[exact(replay_trans en u last bs tx msg Replay Repl)|].
split.
{ exact(LiftG _ (mapped_preserved _ _ _ _ Run Mu) Gl). }
split.
{ pose proof(transfer_table_bindings_at_reached en u move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(cache_slot_below_block origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map (reached_trans _ _ _ _ _ _ Root Seen) Base Span (proj1 Gap) Order High After Ready K Rows Cache A Read Run). }
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz271e.

Module Qz271f.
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
Import Qzdb Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2509 Qz251a Qz21e4 Qz1a59.
Import Qz244b.
Import Qz22b1.
Import Qz251e Qz2526 Qz2529 Qz2ff Qz2524.
Import Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem transfer_commit_replay input ctxt s0 k head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_modify_state_commit)en ->
G en ->Live en ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key en bs tx msg fence first key) ->
has_word en(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return rv),fin) ->G fin /\replay_extension en fin bs tx msg.
Proof.
intros D start G Live Map Site Ge Le PL Before After Output Array Floor Order Sep Ke Run.
pose proof(path_mapped _ _ _ _ Map Site)as Me.
refine((fun result=>conj (proj1(proj1 result))(proj2(proj2(proj2(proj2(proj2(proj1 result))))))) (commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) en fin key rv Me Ge Le Ke Run _ _)).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right;exact(created_key_keep en x bs tx msg fence first key ToJournal K0)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V Here Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V Here Eval)as(Safe & Replay & Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
refine(clear_effects input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Mx (reached_trans _ _ _ _ _ _ Site Hit) Gx Lx PL Before After ltac:(lia) Array ltac:(lia) Order Eval _ _).
+ intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
+ intros a b r tab q Visit _ Ga La Sl T K Ev.
exact(clear_delete start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Visit Ev).
Qed.
End Qz271f.

Module Qz2720.
Import Qz9e3 Qz891.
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
Import Qz1e66 Qz1d6c Qz2564 Qz2566 Qz2437 Qz226a Qz24bd Qz242d Qz1a59 Qz1f41 Qz271e Qz271f Qz1a55 Qz21b3 Qzd8a Qz1830 Qz109f Qz1502 Qzd59 Qzd62 Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz1bf Qz46b Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz17 Qzdfe Qz2ff Qz60f Qz9e5 Qz19d Qz31f Qz1db0 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec Qz6b7.
Import Qz2565.
Import Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_packet_catalog input ctxt s0 k head cell dir floor packet stop ev sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->active_child origin ev ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension en t bs tx msg.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Ev Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & limit & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(transfer_catalog head cell dir floor packet stop ev input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0
Ev Packet PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead FP FB Ge _).
intros u last rv key Seen Su Ready Gu A Read Run.
destruct(destruct_common_rows origin block pl rows n bo arr tx j buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior & (rn & State) & Fl) & _).
refine(transfer_commit_replay input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop msg fence first address key rv
D M (reached_trans _ _ _ _ _ _ Pro Seen) Gu _ PL Before BeforeTx Out BA Low Order Read A Run).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.

Theorem destruct_move_catalog input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension x z bs tx msg.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet L0 PL Out BA Low SP Nib OriginHead FP FB Gx.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(move_packet_catalog input ctxt initial k head cell dir floor packet stop ev start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
(proj1(proj1(proj1(proj2(proj2 B))))) Packet L0 PL Out BA Low SP Nib OriginHead FP FB
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))as(Gz & E).
exact(conj Gz(replay_trans x y z bs tx msg (replay_frame x y bs tx msg eq_refl) E)).
Qed.
End Qz2720.

Module Qz2721.
Import Qzea5.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cba Qz20b5 Qz2565 Qz2589 Qz2104 Qz1f40 Qz1a44 Qz21b1 Qz21b3 Qz20fe Qz2430 Qz1f41 Qzd62 Qz3 Qz436 Qz1bf Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz17 Qz2a3 Qz60f Qz7e Qz1a3 Qz5 Qz1d.
Import Qz2700 Qz26fa.
Import Qz271c Qz2720 Qz1a55 Qz1f42 Qz1830.
Import Qz2100 Qz25ef.
Import Qz1a6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem destruct_catalog_replay cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension s t bs tx msg.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs.
destruct Read as(Loc & Marks & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(B:Qz1d6c.bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj (conj (proj1(proj1 X)) L)Ix))). }
refine(destruct_catalog_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
B (Loc ev E) Order Fetch Call PL ltac:(lia) BA ltac:(lia) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) FP FB Gs _).
intros h site args x body ls rt v z Hit Eq A Here Gx Old En Run Bound.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
exact(destruct_move_catalog input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Root U P Before After (Qz2ff.path_mapped _ _ _ _ M Root) Site Fetch B (Loc ev E) Order Floor Time
Init Journal Hit Eq A Here En Run Bound Old Good L0 PL Out BA Low SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) FP FB Gx).
Qed.

Theorem destruct_catalog_closed cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout
L0 PL Out BA Low SP Nib FP FB Gs.
exact(proj1(destruct_catalog_replay cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)).
Qed.
End Qz2721.

Module Qz2722.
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
Import Qz5 Qze5 Qzf0a Qz1ad0 Qz113c Qzef9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzd6c Qz1a68 Qzefc Qzdb Qz170d Qz19a2 Qz843 Qzefa Qz162 Qzd6b Qz9fd Qz11a3.
Import Qz2068.
Lemma reads_to_head {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
message_warm_order s msg ->beacon_reads s bs tx msg ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->child_message_links s child msg ->
read_head bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order (Cache & Idx & Aa & Ak) Fr Low Gap St Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
pose proof Order as(OL & OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].

unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(gas_cell s msg 152=Word(table_address a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(gas_cell s msg 160=Word(table_address b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' & Sa & Ta);destruct(Ak hp H)as(b' & Sb & Tb).
assert(a'=a)by(apply(reusable_address_unique s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(reusable_address_unique s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:load_table(memory s)msg 152=table_address a)by(change(theWord(gas_cell s msg 152)=table_address a);now rewrite WordA).
assert(B:load_table(memory s)msg 160=table_address b)by(change(theWord(gas_cell s msg 160)=table_address b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(older_instance_apart_child s hp a child RA Floor)(older_instance_apart_child s hp b child RB Floor))))))).
Qed.
End Qz2722.

Module Qz2723.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1d6c Qz2721 Qz1a44 Qz2100 Qz21b3 Qz1efc Qz1a55 Qz2014 Qz2068 Qz24cf Qz2430 Qz2722 Qz1f41 Qzd62 Qzf0a Qzdb Qz3 Qz436 Qz1bf Qz46 Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz17 Qz2a3 Qz2ff Qz60f Qzef9 Qz7e Qz843 Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem destruct_head_reads cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists ev rec,startup_stack t ev rec) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs (ev2 & rec2 & Stack).
destruct(destruct_catalog_replay cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)as(Gt & Replay).
destruct(Replay(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Post & Pins).
destruct Read as(Loc & Marks & _).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(B:Qz1d6c.bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj (conj (proj1(proj1 X)) L)Ix))). }

destruct(readable_destruct_reserved input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P (path_mapped _ _ _ _ M Root) Site Fetch B (Loc ev E) Order Floor Time Layout Orders Marks (proj1(proj1 Good)ev E) Call)
as(_ & Et & Rt & Saved).
pose proof Stack as(Et' & Rt' & _).
unfold active_child in Et,Et';rewrite Et in Et';injection Et' as <-.
rewrite Rt in Rt';injection Rt' as <-.
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt))) Post Fr Lo Sep Stack _).
assert(Cells:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;apply Saved;split.
- right;destruct I as[->| ->];auto.
- pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
unfold child_message_links,load_table;unfold gas_cell in Pins,Cells.
rewrite (Cells 168 (or_introl eq_refl)),(Cells 176 (or_intror eq_refl)),
(Pins 152 (or_introl eq_refl)),(Pins 160 (or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qz2723.

Module Qz2724.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzed7 Qz1cd0 Qzdff Qzdb Qz3 Qz1 Qze7e Qz46 Qze5 Qzd8a Qz45b Qz45f Qz17 Qz90 Qzed6 Qz7e Qz50 Qz5.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Theorem selfbalance_body_local {F} root (start s t:state 64 F) ev msg target r
(P:state 64 F->Prop):
reached root start (function_body guestFn_op_selfbalance) s ->mapped s ->frame_record ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->gas_cell s ev 112=Word msg ->gas_cell s msg 32=Word target ->
(forall x,P x ->active_child x ev) ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall stmt x y o fuel,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->launch_flow o ->P y) ->
(forall mid en z v,evaluate(balance_fee,s)=(None,mid) ->state_frame en=state_frame mid ->reached root start (function_body guestFn_get_account) en ->
has_word en (strlit "addr") target ->P en ->
evaluate(function_body guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(function_body guestFn_op_selfbalance,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:gas_cell mid ev 112=Word msg).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid msg 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite (frame_slot_offset ev j) in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz7e.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter mid en z v Fee eq_refl GetAt eq_refl (Frame mid en eq_refl Lmid) Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl (mapped_preserved _ _ _ _ Body Mm) (Frame z last eq_refl Lz) Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz2724.

Module Qz2725.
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
Import Qz1cd0 Qz1cce Qz21c2 Qz21c4 Qz22b1 Qz225b Qz247f Qz244c Qz2724 Qzdb Qz3 Qz1cad Qz436 Qz46 Qz22 Qz11f8 Qz1ebf Qz1192 Qz45b Qz1c9a Qzf1e Qzf23 Qz17 Qz19b1 Qzdfe Qz13a3 Qz90 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1d6a Qz1d Qz13e9 Qz1175.
Import Qz51 Qz11a8 Qz1cb4 Qz113c Qz1197 Qz1cb5.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Theorem resident_self_reads input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
transaction_fields_after_record h tx ->
(separated_block_account_key bs target \/created_key h bs tx msg fence first target) ->
let P:=fun s=>placed_frame_buffer s ev /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target Fields TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_local body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Buf & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)F)Buf)|].
refine(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
_)).
exists a,b;exact(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))).
- intros stmt x y o fuel Check Mx (Buf & J & Ix & a & b & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(buffered_phrase stmt x y ev rec fuel o Check Mx Fr (conj St Buf) Call Flow))|].
refine(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
_)).
exists a,b;exact(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)).
- intros mid en z v Fee Eq Site Key (Buf & J & Ix & a & b & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Keep:(forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q) ->placed_frame_buffer z ev).
{ intro High;apply(buffer_fields_transfer en z ev).
- exact(get_account_frame_keys en z _ (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))) Get _ (or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold gas_cell;unfold buffer_offset in I.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact Buf. }
destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
{ apply Keep;intros q Hi Top.
exact(get_account_high_k input ctxt s0 k en z v q sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L) _ Kp Key Sp Top Hi U V Get (N.le_trans _ _ _ Time T)). }
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ destruct(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get)as(Iz & Lz).
split;[exact Iz|exists a,b;exact Lz]. }

destruct Live as(_ & J0 & Ix0 & _).
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
Ms Fr (proj1(proj1(proj1 J0))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:preserves_regions h en bs tx msg fence first).
{ apply(regions_frame h mid en _ _ _ _ _ Eq).
apply(regions_stack balance_fee h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr (proj1(proj1(proj1 J0))) Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia) Get)
as(Iz & LinkedZ & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
exact(conj (Keep(proj1(Protected sp Sp))) (conj Jz(conj Iz LinkedZ))).
Qed.
End Qz2725.

Module Qz2726.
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
Import Qz2100 Qz2068 Qz2430 Qz2725 Qz20bf Qzd62 Qzdb Qz3 Qz1cad Qz437 Qz436 Qz1bf Qzd8a Qz22 Qz1c9a Qz17 Qz2a3 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1175.
Import Qz113c Qz50.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Import Ast HostMemory.


Theorem self_read_site input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
transaction_fields_after_record s tx ->readable_launcher bs tx msg fence first s ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
read_head bs pl rows n bo arr tx log builder msg fence first s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder Sys Path Hit U V Time Floor Order Fields Read Fund (Ix & e & r0 & a & b & _ & Lo & _ & ((E & R & _) & L)) Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M (Qz437.declaration_base guestAst _ s0 D) U V Sys Path Hit Time Fund)
as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & Buf).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof St as(Ev & Cur & _).
unfold active_child in E,Ev;rewrite Ev in E;injection E as <-.
rewrite Cur in R;injection R as <-.
refine(simple_dispatch_reads main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b
(or_introl eq_refl) At Fetch Ms Fr Lo Gap (conj(conj St Ix)(conj St L)) _ Call).
intros h y r Site Eq ((_ & Ih) & _ & Lh) Run Good.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(Xh & Rh & _).
destruct(proj1(readable_same bs tx msg fence first s h Eq Read)ev (proj1(proj1(proj1 Xh))))
as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 Lh)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fh:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros spec I;unfold gas_cell;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s). }
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
destruct(resident_self_reads input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target
D Sys Site U V Time Floor Order N Lim Ptr Tgt Fh TK
(conj Bh (conj(conj Xh(conj Rh(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))) Run Good)as(_ & Jy & Iy & aa & ak & Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists aa,ak;exact(conj Sy Ly)].
Qed.
End Qz2726.

Module Qz2727.
Import Qzf61 Qz2089 Qz2061 Qz1a85 Qz2016 Qz46 Qz1c3f Qz1b08.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz2088 Qz2063 Qz205f Qz2068 Qz1f55 Qzd62 Qz1cad Qz13d2 Qz13cd Qz13ce Qz1b19 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz113c Qz22 Qz13c1 Qz1c9a Qzf43 Qzf Qz17 Qz2a3 Qz13a3 Qz2c4 Qz90 Qz2ff Qz60f Qz10 Qz1c30 Qz1be8 Qz7e Qz50 Qz51 Qz1c99 Qz1b90 Qz1a3 Qz5 Qz1d Qzc Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.



Lemma read_packet_owned {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
read_head bs pl rows n bo arr tx log builder msg fence first s ->
packet_prefix_owned s bs tx msg fence first.
Proof.
intros(((Tables & _) & _) & _).
exists(message_table_regions bs pl rows n bo arr tx log builder fence first).
split;[exact Tables|];split;left;left.
- right;right;right;right;right;split;reflexivity.
- right;right;right;left;left;left;split;reflexivity.
Qed.

Lemma shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
(forall root stack ev rec tail l u,
current_chain (dec_clock x) ev rec tail ->
reached Qz1d.entry_call start frame_dispatch_call en ->
nested_frames root stack ((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->placed_frame_buffer en ev ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u /\
(tail=[] \/ forall items,
floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
exists kept,floored_rows u bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo kept /\
forall q,List.In q kept ->List.In q items)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof Live as(Rd & _ & _).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame (dec_clock x) en (dec_clock x) root stack ev rec tail l bs tx msg fence first Nest eq_refl
(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen & Cen & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bx as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest (conj Xen(conj Cen(fun a _=>eq_refl))) Buf)as Effects.
split.
2:{ apply(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E & R & _).
change(executing_stack_state en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
destruct(Effects u Site Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer). }
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(Effects u Site Call)as(((Xu & Cu & Ob) & _) & Owned & Rows).
assert(MG:memory_globals y=memory_globals u)by exact(f_equal(@memory_globals _)End).
assert(Cy:reserved_chain y bs tx msg fence first((ev,rec)::tail))
by exact(reserved_chain_mg u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(xinv_data u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:observed_equal(dec_clock x)y ev rec)by(intros a Cond;change(memory(state_frame y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(reserved_unchanged_chain start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(preserve_driver_chains start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End (read_packet_owned u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(chain_determined y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(tail_separated_frame u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
intros parent prev I.
destruct(nested_records_above _ _ _ _ _ Nest parent prev I)as(Above & Fp).
assert(Hi:above_active_frame en u ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite frame_slot_offset in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(parked_allocations_high en u ev parent prev Hi Fp Above (proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
destruct Rows as[->|Keep];[contradiction|].
pose proof(tail_separated_frame (dec_clock x) en tail bs pl rows n bo arr tx log buf address msg fence first lo
eq_refl (proj2(proj2 Live) ev rec tail Cs))as Init.
destruct(packet_live_rows en en parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
(Init parent prev I))as(items & R0 & Clear).
destruct(Keep items R0)as(kept & R1 & Sub).
apply(packet_from_rows u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo kept R1).
intros r Ir b len c k' Alloc;exact(Clear r (Sub r Ir) b len c k'(Back b len Alloc)).
Qed.

Lemma account_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
(forall root stack ev rec tail l u,
current_chain (dec_clock x) ev rec tail ->
reached Qz1d.entry_call start frame_dispatch_call en ->
nested_frames root stack ((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->placed_frame_buffer en ev ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u /\
(tail=[] \/ forall items,
floored_rows en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items ->
floored_rows u bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items)) ->
Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
refine(shrinking_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Run.
destruct(Body root stack ev rec tail l u Cs Site N J Buf Run)as(Packet & Read & Rest).
split;[exact Packet|split;[exact Read|]].
destruct Rest as[Nil|Keep];[now left|right].
intros items R;exists items;split;[exact(Keep items R)|auto].
Qed.
End Qz2727.

Module Qz2728.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1d6c Qz1cce Qz2068 Qz20c7 Qz20bf Qz11a8 Qzdb Qz3 Qz1cad Qz436 Qz1bf Qz46 Qz1cb4 Qz113c Qz22 Qz11f8 Qz1192 Qz45b Qz1c9a Qzf1e Qzf23 Qz11da Qz17 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d6a Qz1cd1 Qz1d Qz1197 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_buffer input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
let P:=fun s=>placed_frame_buffer s ev /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Buf & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)F)Buf)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Buf & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(buffered_phrase stmt x y ev rec fuel o Check Mx Fr (conj St Buf) Call Flow))|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Buf & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
{ apply(buffer_fields_transfer en z ev).
- exact(get_account_frame_keys en z _ (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))) Get _ (or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold gas_cell;unfold buffer_offset in I.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
refine(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L) _ Kp Key Sp _ _ U V Get (N.le_trans _ _ _ Time T)).
all:try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
- exact Buf. }
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.

Theorem selfbalance_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(forall h,reached main sys body h ->state_frame h=state_frame s ->w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev) /\
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(selfbalance_dispatch_reads input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call). }
refine(simple_packet_dispatch main sys s t root stack ev rec tail l 71 bs tx msg fence first (or_introl eq_refl) At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
destruct(selfbalance_buffer input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys Site U V Time Floor Order N Lim Ch Th (TK h Site Eq)
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))) Run Good)as(By & Jy & _).
exact(conj Jy By).
Qed.
End Qz2728.

Module Qz2729.
Import Qz21ac.
Import Qz9ec.
Import Qz2190.
Import Qz2188 Qzd57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2390 Qz2063 Qz2068 Qz2727 Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz22 Qz13c1 Qz1ba9 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz1a3 Qz5 Qz1d Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.

Import Qz2728 Qz20c9 Qz20c8 Qz2097.
Definition handled_account_step (s t:state 64 HostMemory.HostMemory) j bs tx:Prop:=
~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
((w2n b=49 \/w2n b=63 \/w2n b=59) \/
w2n b=60 \/ (w2n b=71 /\selfbalance_ready (frame_call_state(before_selection s)pc) bs tx)).

Lemma handled_account_iteration input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
metered_head x ->handled_account_step (dec_clock x) y j bs tx ->Head y /\banked_buffer_head start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After KeyGap Past On Step Time Head Live Bx W (Ix0 & W0 & _) Meter (NC & pc & b & Pc & Fetch & Kind).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(account_dispatch_iteration input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) en eq_refl (conj Ix0 W0))
as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Past))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(reached_iteration_dispatch _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
destruct Kind as[Kind|[Copy|(Code & Ready)]].
{ destruct(account_dispatch_packet input ctxt s0 k sys en u (w2n b) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Buf Fetch Call)as(A & B).
refine(conj A(conj B _)).
right;intros items Rows.
exact(account_dispatch_rows input ctxt s0 k sys en u (w2n b) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak first (n2w 0) address lo items
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call). }
{ unfold w2w in Fetch;rewrite Copy in Fetch.
destruct(extcopy_dispatch_packet input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D (proj1(meter_ranges x en Meter eq_refl)) Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call)as(A & B).
refine(conj A(conj B(or_intror _))).
intros items Rows.
exact(extcopy_dispatch_rows input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak first (n2w 0) address lo items
D (proj1(meter_ranges x en Meter eq_refl)) Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows). }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
pose proof (selfbalance_dispatch_packet input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak
D Sys Here U P TimeSys Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption]) Lo J Ix L Buf Fetch Call)as Out.
refine(conj(proj1 Out)(conj(proj2 Out)(or_intror _))).
intros items Rows.
refine(selfbalance_dispatch_rows input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak first (n2w 0) address lo items
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt _ Lo J Ix L Rows Fetch Call).
intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption].
Qed.
End Qz2729.

Module Qz272a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz1925 Qz20b3 Qz20b2 Qz20b4 Qz2089 Qz2087 Qzd62 Qz1b19 Qzd91 Qz1bf Qzd8a Qz113c Qzd57 Qz1c9a Qz17 Qz13a3 Qz1793 Qz90 Qz7e Qz1b90 Qz5 Qz1d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Import ListNotations.

Lemma log_active_effects {F}(start en u:state 64 F) root stack ev rec tail l op bs tx msg fence first hp:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call en ->
160<=op<=164 ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
reserved_chain en bs tx msg fence first((ev,rec)::tail) ->
placed_frame_buffer en ev ->guest_arenas en ->copy_ready en ->scratch_log en ->
heap_ptr_at en hp ->w2n hp<=scratchStart ->
evaluate(frame_dispatch_call,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\placed_frame_buffer u ev) /\
log_footprint en u ev rec hp (log_heap hp).
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Scratch Ptr Hi Call.
pose proof(scratch_log_storage en ev rec tail l hp X Ptr Hi Scratch)as Storage.
destruct(copy_cells en ev Buf Arena (Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
split.
- exact(log_packet_dispatch start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
- exact(log_protected_dispatch start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call).
Qed.

Lemma log_stable_handler (start:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo en op:
mapped start ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas en ->(forall ev,active_child en ev ->placed_frame_buffer en ev) ->
160<=op<=164 ->copy_ready en ->scratch_log en ->
stable_handler_at start bs pl rows n bo arr tx log buf address msg fence first lo op en.
Proof.
intros M Before After Arena Buf Range Ready Scratch u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(dispatch_counter_frame en u _ Men Bn (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Witness as(Pw & Rpe & Pfx & Pk).
pose proof Rpe as(hp & _ & _ & _ & H & A & Max & _).
destruct(log_active_effects start en u root stack ev rec tail l op bs tx msg fence first hp M Site Range Bn Men Nest Xen Cen
(Buf ev (proj1(proj1(proj1 Xen)))) Arena Ready Scratch H Max Call)
as(((Xu & Cu & Ob) & _) & _ & Bs & Ts & Keep & _ & stop & Top & Al & Span).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
exact(reserved_tables_across_older_frame en u bs tx msg fence first hp stop Pw Rpe H Top Al Span Bs Ts Dom Be Keep).
- intros parent prev I Back Live.
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp stop
Live H Top Al Span Before After Dom Be).
+ intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply J;cbn;tauto].
+ intros a _;exact(Keep a).
+ intros b len Alloc;left;exact(Back b len Alloc).
Qed.
End Qz272a.

Module Qz272b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2088 Qz20b4 Qz272a Qz2097 Qz2063 Qz2087 Qz1f55 Qz1cad Qz437 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz22 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz90 Qz60f Qz62f Qz10 Qz7e Qz1a3 Qz5 Qz1d Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Lemma log_packet_iteration input ctxt s0 k lower head x y j pc (b:word 8) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->160<=w2n b<=164 ->
metered_head x ->scratch_log en ->Head y /\banked_buffer_head start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Range Meter Scratch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(consumer_arenas start x frame_loop lower M(declaration_base guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(meter_ranges x en Meter eq_refl))as Ready.
split.
- apply(stable_iteration start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
refine(log_stable_handler start bs pl rows n bo arr tx log buf address msg fence first lo en _ M Before After Arena _ Range Ready Scratch).
destruct Bx as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
intros ev Act;change(active_child x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold active_child in E,Act;rewrite E in Act;injection Act as <-;exact Buf.
- apply(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf Fe Gap.
destruct Live as((Full & C) & _).
destruct(proj1 Full)as(ev & rec & tail & root & stack & X & N & Spill & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame (dec_clock x) en (dec_clock x) root stack ev rec tail l bs tx msg fence first N eq_refl
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
change(executing_stack_state en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof Ca as(owns & (hp & _ & _ & _ & Ptr & _ & Hi & _) & _).
destruct(log_active_effects start en u root stack ev rec tail l (w2n b) bs tx msg fence first hp
M Site Range Fetch Men N Xa Ca Buf Ba Ready Scratch Ptr Hi Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer).
Qed.
End Qz272b.

Module Qz272c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1bae Qz2177 Qz1cb6 Qz1cba Qz20cd Qzd62 Qz2f5 Qz160b Qz1bf Qz17 Qz2ff Qz7e Qz50 Qz160c Qz5 Qz67b Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.


Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).


Lemma blockhash_cache (a b:state 64 F):
mapped start ->reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 64)) ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a ->
evaluate(frame_dispatch_call,a)=(None,b) ->C a ->C b.
Proof.
intros Ms Site Fetch (ev & rec & ca & cb & Fr & Low & Gap & St & _) Body Cache kb Key.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
assert(K:FLOOKUP(globals a)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & (h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(heap_ptr_at a h)in H;change(heap_ptr_at a hp)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P;auto).
subst h.

pose proof Layout as(_ & _ & _ & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Max.
destruct(ancestor_sparse_dispatch start a b ev rec (n2w 64) bs Ms Site ancestor_byte_checked Fetch Fr Low Gap St Bs ltac:(lia) Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(cache_regions_frame (state_frame a)(state_frame b) hp hp ws item R (N.le_refl _) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).

+ intros c len q Seg Fit;apply W.
* specialize(Record c len Seg);unfold outside_ancestor,segment_apart,contained_word in *;lia.
* pose proof(cache_regions_fit (state_frame a) hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(ancestor_lookup_layout (state_frame a)(state_frame b) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Outside Bound;apply W;[exact Outside|lia].
Qed.
End Cache.
End Qz272c.

Module Qz272d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdf9 Qz1ace Qz217b Qz20cd Qzd62 Qz2f5 Qz1bf Qz22 Qz99a Qz1703 Qz1ba9 Qz1baa Qz1ccc Qz17 Qz90 Qz2ff Qz7e Qz50 Qz5 Qz67b Qz1d Qz9ec Qz6b7 Qzc6c Qz1c57 Qz4b.
Import Qze5f Qz13e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import ListNotations.

Theorem tload_cache input ctxt s0 k a out bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 92)) ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
sload_head_cache start (state_frame a) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame out) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder D start Site Fetch (ev & rec & ca & cb & Fe & Low & Gap & St & Rp & _) Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0 & _ & _ & _ & Hp0 & Al & Hi0 & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n heap_limit)with scratchStart in Hi0.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(block_key_address bs)+52<=scratchStart)by lia.
destruct(tload_hole_dispatch input ctxt s0 k a out ev rec kb(block_key_address bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_ & Keys & Wint).



refine(cache_dispatch_frame start bs pl rows n bo arr tx log buf msg fence first a out M Call (fun key I=>Keys key (in_or_app _ _ _ (or_introl I))) _).
intros key ws item hp old fresh warm Bind Work (_ & SK & KB & _) Ready Layout x End Cell.
rewrite Kb in Bind;injection Bind as <-.
pose proof Layout as(_ & _ & Max & _);change(w2n heap_limit)with scratchStart in Max.
apply Wint;[|lia].
destruct Cell as[(c & len & Seg & C)|Cell].
{ specialize(SK c len Seg);specialize(KB c len Seg).
unfold segment_apart in KB,SK;unfold contained_word in C;unfold tload_keep;lia. }
pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
split;[right;lia|].
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;apply Qzdf9.active_key_region).
specialize(Away _ _ b len Key Seg);unfold segment_apart in Away;lia.
Qed.
End Qz272d.

Module Qz272e.
Import Qz1.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz5 Qz17 Qz2a3 Qz7e Qz1c6 Qz1c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1c5.
Import Parameters.
Import SourceSemantics.
Import Qz90.
Import Qz17.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1c6.
Import Qze5 Qz4b Qz1bff Qz113c Qz5f Qz62f Qz60f Qz13c1 Qz1a3.
Import Qz2068 Qz20b5 Qz1ace Qz11f6 Qzf1e Qzd8a Qz13ce Qz1b14 Qz2da Qzdb Qz1bf Qz46 Qz50 Qz2ff.
Import Qz1c0b Qz1bbf Qz1c09 Qz1414 Qz4eb Qz1bed Qzef9 Qze5f.
Import Qz1c12 Qz1c72 BBCopy Qz162 Qz1ccc Qzf1b Qzdea.
Import Qz2069 Qz1c97 Qz436 Qz1ccd.

Import Qz217b Qz1cba Qz20c9 Qz20cd Qz14f4 Qz67b Qz11fa.
Theorem cache_memory_dispatch input ctxt s0 k (s t:state 64 HostMemory.HostMemory) v ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->read_memory_code s v ->
w2n sponge_frontier<=w2n bs ->Qz1c96.keccak_ready s ->
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
eval s frame_opcode_fetch=Some(ValWord(n2w v)) ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.
Proof.
intros Decl start Site Kind Sponge Kready M A X Buf Fetch (child & r & a & b & Fr & Lo & Gap & St & L) Call.
pose proof(proj1 X)as(E & R & _ & Bank);pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Ptr & Align & Lim & _).

destruct(memory_read_interval input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)
as(_ & Keys & Interval).
refine(cache_dispatch_frame start bs pl rows n bo arr tx log buf msg fence first s t M Call Keys _).
intros kb world item top olds new hot _ (Room & _) _ Cache Layout q End Cell.
pose proof(proj1 Layout)as P;change(heap_ptr_at s top)in P.
unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
apply Interval;[|exact End].
destruct Cell as[(c & len & Seg & Cell)|Cell].
- unfold contained_word in Cell;destruct Seg as[(-> & _)|Seg];[lia|].
destruct Cache as(_ & _ & _ & Before & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia.
- pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Qz272e.

Module Qz272f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzed7 Qz1d6c Qz1cce Qz1d78 Qz1ef0 Qz2193 Qz2191 Qz1ef2 Qz1ef1 Qz1cc4 Qz1d77 Qz1d72 Qzd62 Qzdff Qz3 Qz1 Qz1cad Qze7e Qz437 Qz436 Qz46 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qzdfe Qz13a3 Qzed6 Qz2ff Qz60f Qzef9 Qz7e Qz12f9 Qz115a Qz50 Qz51 Qz1a3 Qz5 Qz1d6a Qz1d Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_cache input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1d.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->cache_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall en z v,ext=true ->reached main sys (account_lookup_body ext) en ->
evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
guest_arenas en ->has_word en(strlit "addr")(ev+n2w 240)%w ->
(exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->cache_prefix en ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
startup_stack t ev rec /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,state_frame y=state_frame x ->
startup_stack x ev rec /\cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
startup_stack y ev rec /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq (St & C);exact(conj(startup_stack_data x y ev rec(f_equal (@memory_globals _)Eq)St)
(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(cache_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done & Saved & _)|(u1 & l1 & _ & S1 & M1 & B1 & C1 & _ & _ & _ & R1 & F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(cache_mask_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & C2 & _ & _ & A2 & _ & R2 & F2);apply(Move l2 l1 F2).
destruct(cache_access_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done & Saved & _)|(u3 & l3 & c & S3 & M3 & B3 & C3cache & _ & _ & Loc3 & R3 & F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ split;[exact(proj1(indexed_stack_phrase_flow chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Lf C3cache). }
pose proof(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Logic.I C3cache)as C4cache.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1d.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(local_warm_prefix u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) C4cache A4 C4 E5)as C5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & _ & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Move last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
pose proof(cache_frame_eq u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia) Arena5 Kaddr (ex_intro _ aa(ex_intro _ ak Ben)) Cen).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia) Work Sponge _ Kp Kb Kaddr Cen). }
assert(Post:exists a1 b1,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
destruct Ben as(_ & _ & (_ & Len) & Hen).
destruct(account_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia) Body)as(Hz & Lz).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1 & b1 & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(bal_inv_frame h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(balance_phrase h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(cache_frame_eq z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End Qz272f.

Module Qz2730.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz272f Qz1ef2 Qz21a1 Qz20bf Qz20cd Qz3 Qz2f5 Qz1cad Qz160b Qz436 Qz1bf Qz22 Qz11f8 Qz1c9a Qzf1e Qzf23 Qz17 Qzdfe Qz13a3 Qz90 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz160c Qz5 Qz1cd2 Qz1d Qz219e Qz1d76 Qze5 Qz4b Qz46.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem balance_dispatch_cache input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
assert(K:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,s) (proj1 Ms) eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(cache_frame_eq t (state_frame t) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(simple_cache main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(cache_frame_eq (state_frame s) h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(account_tail_cache input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 ltac:(intros en z v E;discriminate E) Run Good Ty).
- exact(account_tail_cache input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 ltac:(intros en z v E;discriminate E) Run Good Ty).
- refine(account_tail_cache input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr (aa & ak & _ & _ & _ & (RM & CacheCode & Idx) & _) CacheEn.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(ext_code_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End Qz2730.

Module Qz2731.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d6c Qz219f Qz21a0 Qz1ef2 Qz21a1 Qz1cc4 Qz20c5 Qz20c6 Qz1d84 Qz20cd Qz3 Qz2f5 Qz1cad Qz160b Qz436 Qz1bf Qzd8a Qz113c Qz22 Qz11f8 Qz45b Qz1c9a Qzf1e Qzf23 Qz17 Qzdfe Qz13a3 Qz90 Qz11d3 Qz2ff Qz60f Qzef9 Qz31f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz160c Qz5 Qz1d Qz1197.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem cache_extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
witness_cache_after_workspaces start ws ->cache_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(cache_copy_lookup input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(cache_copy_tail u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(cache_frame_eq last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.

Theorem extcopy_dispatch_cache input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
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
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(K:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,s) (proj1 Ms) eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(cache_frame_eq t (state_frame t) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(simple_cache main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 8) At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(cache_frame_eq (state_frame s) h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
exact(cache_extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Work Ch0 Run Good).
Qed.
End Qz2731.

Module Qz2732.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1cb6 Qz1cba Qz20ce Qz20b5 Qz2068 Qz20cd Qz20db Qzd62 Qz3 Qzf3a Qz455 Qz2f5 Qz456 Qz1 Qz160b Qz1bf Qz1c5 Qz1c6 Qze5 Qz1c2 Qz45a Qzf43 Qz11fa Qzf Qz17 Qzf3f Qz2a3 Qz2c4 Qz2ff Qz3c Qz1911 Qzef9 Qz19d Qz7e Qz12f9 Qz50 Qz1985 Qz197d Qz1a3 Qz160c Qz5 Qz67b Qz1d Qz162 Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).

Lemma priced_cache (a b:state 64 F) ev rec (op:word 8):
mapped a ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->C a ->C b.
Proof.
intros M Fr Low Gap St Price Fetch Body Cache kb Key.
assert(K:FLOOKUP(globals a)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & (h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(heap_ptr_at a h)in H;change(heap_ptr_at a hp)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P;auto).
subst h.
destruct(priced_dispatch_footprint a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(cache_regions_frame (state_frame a)(state_frame b) hp hp ws item R (N.le_refl _) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
+ intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit (state_frame a) hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame (state_frame a)(state_frame b) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply W;exact(lookup_layout_below (state_frame a) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.

Definition cache_transitions_for (head:state 64 F) cut (pending:state 64 F ->word 8 ->Prop):Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->cut<clock b ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->C a ->C b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->cut<clock b ->read_origin head a b ->~priced_stack_at a op ->pending a op ->C a ->C b).

Theorem cache_past head cut:
mapped head ->(cut<clock head ->enters_loop frame_guard (initial_frames head)=true ->C head) ->cache_transitions_for head cut (fun _ _=>True) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)) ->
forall x,Qzf43.driver_prefix head x ->cut<clock x ->reached driver head frame_loop x /\(enters_loop frame_guard x=true ->C x).
Proof.
intros Mh Seed (Finish & Other) Warm x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply reaches_frame_loop|exact(Seed Bound)].
- destruct(frame_loop_enter u On)as(w & Guard & NZ & Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At & Live).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter (or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,state_frame a=state_frame(dec_clock u) ->state_frame b=state_frame v ->
clock b=clock v ->read_origin head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(iteration_launch_results driver head _ v (path_code _ _ (proj1 Mh) _ _ Inside) Inside Iter)
as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
+ assert(Go:~has_word fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(frame_loop_enter _ Again)as(ww & Test & Pos & _).
pose proof(leave_word (dec_clock u) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Test;rewrite Go in Test;injection Test as <-;contradiction Pos;reflexivity. }
change(C fin).
apply(Finish mid fin Site Done End Bound (Origin mid fin Frame eq_refl eq_refl));[|exact Go|unfold sload_head_cache;rewrite Frame;exact Live].
intros(Kind & Clean);apply Go.
assert(Epi:forall ep,evaluate(Qz455.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ destruct Clean as[Ok|(z & Snap & Count)];intro ep;[exact(clean_epilogue_state mid ep (path_code _ _ (proj1 Mh) _ _ Site) Ok)|exact(matched_epilogue_state mid ep z (path_code _ _ (proj1 Mh) _ _ Site) Snap Count)]. }
destruct(framed_root_finish_evaluation mid fin Done Epi Kind End)as(ep & Same & Exit).
exact(root_finish_clears_go ep fin Exit).
+ set(a:=frame_call_state(before_selection(dec_clock u))pc)in *.

destruct(frame_fetch_byte a out Body)as(op & Fetch).
change(C out).
destruct(classic(priced_stack_at a op))as[Price|No].
* destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock u)a eq_refl
(Warm u Past On ltac:(exact(N.lt_trans _ _ _ Bound Strict))))as(ev & rec & ca & cb & Fr & Lo & Gap & Stack & _).
exact(priced_cache a out ev rec op (path_mapped _ _ _ _ Mh Site) Fr Lo Gap Stack Price Fetch Body Live).
* exact(Other a out op Site Fetch Body Bound (Origin a out eq_refl eq_refl eq_refl) No Logic.I Live).
Qed.
End Cache.

Theorem sload_caches_from_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo:
mapped head ->(cut<clock head ->enters_loop frame_guard (initial_frames head)=true ->
sload_head_cache start (state_frame head) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
cache_transitions_for start bs pl rows n bo arr tx log buf msg fence first head cut (fun _ _=>True) ->
sload_cache_steps start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Seed Past Steps x y en u P On Run Next Time _ _ _ _.
pose proof(evaluate_clock _ _ _ _ Run)as Lt;change(clock y<=clock x-1)in Lt.
refine(proj2(cache_past start bs pl rows n bo arr tx log buf msg fence first head cut M Seed Steps _ x P ltac:(lia))On).
intros z Q G T;destruct(Past z Q G T)as(_ & _ & _ & Warm & _);exact Warm.
Qed.


Import Qz2095 Qz272c Qz217b Qz272d.

Import Qz272e Qz20c9 Qz20fe Qz2097 Qz2094 Qz1f55 Qz113c Qz5f Qz13ce Qz60f Qz62f Qz13c1 Qz436 Qz2069.
Import HostMemory.
Import Qz2730 Qz21a1 Qz2e3 Qz1207 Qz1ba9 Qz1c9a Qz46 Qz1cad Qzd8a.
Import Qz2731 Qz2101 BBCopy.

Definition cache_account_case (a:state 64 HostMemory.HostMemory) bs tx (v:N) :=
(v=49 \/v=63 \/v=59) \/ v=60 /\copy_ready a \/ v=71 /\selfbalance_ready a bs tx.

Definition cache_direct_case a bs tx msg fence first v:=
cache_account_case a bs tx v \/ 160<=v<=164 /\cache_log_ready a bs tx msg fence first.

Definition cache_transitions (start:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first head cut :=
cache_transitions_for start bs pl rows n bo arr tx log buf msg fence first head cut (fun a op=>List.In (w2n op) packet_writers /\ w2n op<>60 /\ ~cache_direct_case a bs tx msg fence first (w2n op)).

Theorem system_cache_steps input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=cut ->past_meter head (cut+1) ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
witness_storage_cache head bs ws item ->witness_cache_after_workspaces start ws ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
cache_transitions start bs pl rows n bo arr tx log buf msg fence first head cut ->
sload_cache_steps start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start M Base Sponge U P Le Meter Sys Path TimeSys Cache Work Past Steps.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Path))as Mh.
refine(sload_caches_from_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo Mh _ Past _).
2:{
destruct Steps as(Finish & Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin No _.
pose proof Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(Past pre Prefix On ltac:(lia))as(((Full & Own) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buf & _) & Index & Warm & _).
pose proof(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(dec_clock pre)a Frame Warm)as Live.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Path At))as Site.
destruct(classic(read_arithmetic op))as[Ar|Ar].
- exact(arithmetic_cache bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k a b op D M Site Ar Fetch Live Run).
- destruct(classic(w2n op=64))as[B|B].
+ unfold w2w in Fetch;rewrite B in Fetch.
exact(blockhash_cache start bs pl rows n bo arr tx log buf msg fence first a b M Site Fetch Live Run).
+ destruct(classic(w2n op=92))as[T|T].
* unfold w2w in Fetch;rewrite T in Fetch.
exact(tload_cache input ctxt s0 k a b bs pl rows n bo arr tx log buf msg fence first D Site Fetch Live Run).
* destruct(classic(read_memory_code a(w2n op)))as[Mem|Miss].
2:{ destruct(classic(cache_direct_case a bs tx msg fence first (w2n op)))as[Account|Rest].
2:{ apply(Other a b op At Fetch Run Time Origin No);split.
2:{ split;[|exact Rest]. intro Copy;apply Rest;left;right;left.
exact(conj Copy(proj1(meter_ranges pre a (Meter pre Prefix On ltac:(lia)) Frame))). }
destruct(memory_partition a _ Miss (pending_read_byte a op Ar B T No))as[Writer|(_ & Bad)];[exact Writer|].
exfalso;exact(proj2(proj2(meter_ranges pre a (Meter pre Prefix On ltac:(lia)) Frame)) _ Bad). }
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(Own ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
destruct Account as[Account|(Range & Logs)].
2:{ pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Path)(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(A:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Frame;exact Arena).
assert(F:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buf).
pose proof(proj1(meter_ranges pre a (Meter pre Prefix On ltac:(lia)) Frame))as Span.
exact(log_dispatch_cache start a b root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
M Site Range Fetch N Xa F A Span Logs Run). }
destruct Live as(child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
pose proof(indexed_handles_frame (dec_clock pre) a _ _ _ _ _ _ _ _ _ _ _ _ Frame Index)as Ix.
unfold w2w in Fetch;destruct Account as[Kind|[(Code & Span)|(Code & Ready)]].
{ exact(balance_dispatch_cache input ctxt s0 k sys a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Sys (reached_trans _ _ _ _ _ _ Path At) U P TimeSys Sponge Order N
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run). }
{ rewrite Code in Fetch.
assert(Buffer:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buf).
exact(extcopy_dispatch_cache input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Span Buffer Sys (reached_trans _ _ _ _ _ _ Path At) U P TimeSys Sponge Order N
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run). }
rewrite Code in Fetch;destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
exact(selfbalance_dispatch_cache input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak
D Sys (reached_trans _ _ _ _ _ _ Path At) U P TimeSys Sponge Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj Xa(conj Ca(fun addr _=>eq_refl))) Ix L Fetch Run). }
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Path)(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:state_frame a=state_frame pre)by exact Frame.
assert(A:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Fr).
assert(E:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Fr).
assert(F:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Fr).
unfold w2w in Fetch.
exact(cache_memory_dispatch input ctxt s0 k a b (w2n op) ev rec bs pl rows n bo arr tx log buf msg fence first
D Site Mem Sponge (keccak_ready_at_dispatch start a M Base Site) (path_mapped _ _ _ _ M Site) A E F Fetch Live Run).
}
intros Bound On.
destruct(Past (initial_frames head) (prefix_entry head) On Bound)as(_ & _ & _ & Warm & _).
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(dec_clock(initial_frames head))head eq_refl Warm)as(ev & rec & ca & cb & _ & _ & _ & _ & L).
exact(system_sload_cache_seed input ctxt s0 k sys driver head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item
D Sys Path Cache Work (proj1 L)).
Qed.
End Qz2732.

Module Qz2733.
Import Qz31c Qz9ec Qz20cd.
Import Qz2729.
Import Qz20db Qz20da Qzd57.
Import Qz20bc Qz272b Qz20b4 Qz20b7 Qz20d7 Qz3 Qz20d1 Qz20d6.
Import Qz20d0.
Import Qz20a4 Qz209c.
Import Qz2098.
Import Qz1.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz5 Qz17 Qz2a3 Qz7e Qz1c6 Qz1c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1c5.
Import Parameters.
Import SourceSemantics.
Import Qz90.
Import Qz17.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1c6.
Import Qz1bff Qz113c Qz5f Qz62f Qz60f Qz13c1 Qz1a3.
Import Qz2068 Qz20b5 Qz1ace Qz11f6 Qzf1e Qzd8a Qz13ce Qz1b14 Qz2da Qzdb Qz1bf Qz46 Qz50 Qz2ff.
Import Qz1c0b Qz1bbf Qz1c09 Qz1414 Qz4eb Qz1bed Qzef9 Qze5f.
Import Qz1c12 Qz1c72 BBCopy Qz162 Qz1ccc Qzf1b Qzdea.
Import Qz2069 Qz1c97 Qz436 Qz1ccd.
Import Qz20c9 Qz2097 Qz2095 Qz2094 Qz2cd Qz1205 Qz11d3 Qz1985 Qz1911 Qz2063 Qz1f55 Qzf43 Qz2c4 Qz250 Qzc Qz10 Qzf Qz1c2 Qz7f Qz190e Qzfad Qz84d.
Import ListNotations.
Import Qz20fe Qz2732 Qzc31 Qz12f9.
Definition funded_read_bytes:list N:=after_accounts.
Lemma funded_writer_byte v:List.In v packet_writers ->v<>49 ->v<>59 ->v<>60 ->v<>63 ->List.In v funded_read_bytes.
Proof.
intros W A B C D.
assert(T:forallb(fun x=>existsb(N.eqb x)(49::59::60::63::funded_read_bytes))packet_writers=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)T v W)as In;apply existsb_exists in In as(u & U & E).
apply N.eqb_eq in E;subst u;destruct U as[<-|[<-|[<-|[<-|U]]]];congruence || assumption.
Qed.

Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@active_warm_driver HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first).
Definition funded_reads (head:state 64 HostMemory.HostMemory) lower:Prop:=
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->clock b=lower ->read_origin head a b ->~simple_root_finish a ->
~has_word b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->clock b=lower ->read_origin head a b ->RH a ->~read_memory_code a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(160<=w2n op<=164 ->~log_ready a bs tx msg fence first) ->
(~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~indexed_opcode_case a op ->~priced_stack_at a op ->List.In(w2n op)funded_read_bytes ->
(forall ev,active_child a ev ->cell_nat a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->~warm_dispatch_case a op ->~priced_stack_at a op ->List.In(w2n op)funded_read_bytes ->W b)).



End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition handled_log_step {F}(s t:state 64 F) j bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
let en:=frame_call_state(before_selection s)pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) /\160<=w2n b<=164 /\(scratch_log en \/prepared_log en bs pl rows n bo arr tx log buf address msg fence first lo).

Definition funded_packet_steps (start head:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=separated_head start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
enters_loop frame_guard y=true ->clock y=lower ->metered_head x ->Head(dec_clock x) ->banked_buffer_head start x ->
source_work statement_steps frame_iteration (dec_clock x)=Some j ->funded_pending (dec_clock x)y j ->~handled_log_step (dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo ->
~handled_account_step (dec_clock x)y j bs tx ->Head y /\banked_buffer_head start y).


(* For reads and packet writes above the cut the successor itself belongs
   to Earlier. Only the exact boundary needs a new preservation proof.
   Gas and cache steps may use the meter on strictly earlier inputs. *)
Lemma earlier_read_successor cut a b:
Earlier cut ->read_origin head a b ->cut<clock b ->
read_head bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros Past (pre & next & Prefix & On & Run & Active & _ & Frame & Eq & _) Strict.
destruct(Past next (Qzf43.prefix_next head pre next Prefix On Run) Active ltac:(lia))
as(_ & _ & Ix & Warm & _).
exact(read_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock next) b Frame (conj Ix Warm)).
Qed.

Definition boundary_meter (start head:state 64 HostMemory.HostMemory) cut bs tx:Prop:=
forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit.

(* A cache obligation only for SLOAD dispatches on active, continuing iterations. *)
Definition boundary_cache (start head:state 64 HostMemory.HostMemory) cut bs pl rows n bo arr tx log buf msg fence first:=
forall x y en u,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->reached frame_iteration(dec_clock x)frame_dispatch_call en ->
eval en frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->clock y<=clock u ->
sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.

Definition funded_steps lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->
(past_meter head (cut+1) ->
(boundary_cache start head cut bs pl rows n bo arr tx log buf msg fence first \/
cache_transitions start bs pl rows n bo arr tx log buf msg fence first head cut) /\
boundary_meter start head cut bs tx) /\
(past_meter head cut ->funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
funded_reads bs pl rows n bo arr tx log builder msg fence first head cut).

Definition beacon_steps lower:Prop:=
memory_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower \/funded_steps lower.

Theorem funded_meter_from_earlier lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(exists n,reflected_potential 1 head=Some n /\n<=30000002) ->
(forall ev,active_child head ev ->len_aligned head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n sponge_frontier<=w2n bs ->
(exists ws item,witness_storage_cache head bs ws item /\witness_cache_after_workspaces start ws) ->
funded_steps lower ->forall cut,lower<=cut ->Earlier cut ->past_meter head cut.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge (ws & item & Init & Workspaces) Steps.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose (CacheAt:=fun c=>sload_cache_steps start head c bs pl rows n bo arr tx log buf msg fence first).
assert(MeterAt:forall cut,lower<=cut ->Earlier cut ->meter_steps head (cut+1) ->CacheAt (cut+1) ->
meter_steps head cut /\CacheAt cut).
{ intros cut Le EarlierAt Advances Older.
assert(Prev:past_meter head (cut+1))by exact(meter_past head (cut+1) (meter_initial head Meter Aligned) Advances).
destruct(proj1(Steps cut Le EarlierAt) Prev)as(Cases & Pending).
assert(Next:sload_meter_steps start head cut bs tx).
{ intros x y Prefix On Run Active Time Bank Arena base credit Live Cap j Work Kind.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
- exact(Pending x y Prefix On Run Active Eq Bank Arena base credit Live Cap j Work Kind).
- destruct(Advances x y Prefix On Run Active ltac:(lia) base credit Live Cap)as(remaining & (Gas & Align) & Bound).
split;[exact Align|intros e _ _ _ _;exists remaining;auto]. }
assert(Cache:sload_cache_steps start head cut bs pl rows n bo arr tx log buf msg fence first).
{ destruct Cases as[Done|Rest].
- intros x y en u Prefix On Run Active Time.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+ exact(Done x y en u Prefix On Run Active Eq).
+ exact(Older x y en u Prefix On Run Active ltac:(lia)).
- rewrite Equal in B0,M,Root,Sys,Rest,U,P,EarlierAt,Workspaces |- *.
exact(system_cache_steps input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower
Decl M B0 Sponge U P Le Prev Sys Path TimeSys Init Workspaces EarlierAt Rest). }
split;[|exact Cache].
assert(StepAt:local_meter_steps start head cut).
{ assert(Block:forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->local_block x).
{ intros x Pr On Time;destruct(EarlierAt x Pr On Time)as((_ & Owned & _) & _).
exact(block_at_packet x bs tx msg fence first Owned). }
rewrite Equal in B0,M,Root,Sys,Cache,Next,U,P,EarlierAt,Workspaces |- *.
exact(writer_meter_sound input ctxt s0 k head cut Decl M Root Block
(self_meter_sound input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Root Sponge U P Le EarlierAt
(account_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Sys Path TimeSys Sponge U P Le EarlierAt
(log_meter_sound (set_clock k s0) head cut bs pl rows n bo arr tx log buf address msg fence first lo M Root EarlierAt
(tstore_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P Journal After EarlierAt
(sload_meter_sound input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P EarlierAt Cache Next)))))). }
pose proof(local_meter_sound start head lower cut M B0 Root U P Le
(fun x Pr On Time=>proj1(proj2(EarlierAt x Pr On Time))) StepAt)as Transition.
exact Transition. }
intros cut Le EarlierAt.
assert(Go:forall d c,clock head<=c+d ->cut<=c ->meter_steps head c /\CacheAt c).
{ induction d as[|d IH]using N.peano_ind;intros c Span High.
- split.
+ intros x y Prefix On Run Active Time.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached head y
(Qzf43.prefix_next head x y Prefix On Run)));lia.
+ intros x y en u Prefix On Run Active Time.
pose proof(path_clock_bound _ _ _ _ (buffer_prefix_reached head y
(Qzf43.prefix_next head x y Prefix On Run)));lia.
- destruct(IH (c+1) ltac:(lia) ltac:(lia))as(Adv & Cache).
refine(MeterAt c ltac:(lia) _ Adv Cache).
intros x Prefix On Time;exact(EarlierAt x Prefix On ltac:(lia)). }
exact(meter_past head cut (meter_initial head Meter Aligned)
(proj1(Go (clock head) cut ltac:(lia) (N.le_refl _)))).
Qed.

Theorem beacon_steps_sound lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(exists n,reflected_potential 1 head=Some n /\n<=30000002) ->
(forall ev,active_child head ev ->len_aligned head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n sponge_frontier<=w2n bs ->
(exists ws item,witness_storage_cache head bs ws item /\witness_cache_after_workspaces start ws) ->
beacon_steps lower ->memory_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed [Direct|Steps];[exact Direct|].
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
intros cut Le EarlierAt.
pose proof(funded_meter_from_earlier lower input ctxt s0 k sys Decl Equal M B0 Sys Path TimeSys U P
Meter Aligned Journal After Before KeyGap Sponge Seed Steps cut Le EarlierAt)as Past.
destruct(proj2(Steps cut Le EarlierAt) Past)as(Packet & Finish & Dispatch).
split;[|split].
2:{ intros a b At Done Run Time Origin Other Go Live.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
- exact(Finish a b At Done Run Eq Origin Other Go Live).
- exact(earlier_read_successor cut a b EarlierAt Origin ltac:(lia)). }
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y (Qzf43.prefix_next head x y Prefix On Eval) Active ltac:(lia))
as(Sep & Buf & _);exact(conj Sep Buf). }
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(handled_log_step (dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC & pc & b & Pc & Fetch & Range & Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank |- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(log_prepared_iteration input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia) Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(log_packet_iteration input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia) Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(handled_account_step (dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank |- *.
exact(handled_account_iteration input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia) Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No & pc & b & Pc & Fetch & NE & NS & Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_ & Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(meter_ranges x (dec_clock x) Bound eq_refl)) _ Bad).
- intros a b op At Fetch Run Time Origin Live No A D B C Self.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
2:{ destruct(earlier_read_successor cut a b EarlierAt Origin ltac:(lia))as(Ix & Warm).
split;intros;assumption. }
pose proof Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(meter_ranges pre a (Past pre Prefix On ltac:(lia)) Frame)as(Copy & _ & Safe).
assert(Not60:w2n op<>60)by(intro H;exact(C H Copy)).
assert(Classify:read_writer a(w2n op) ->List.In(w2n op)funded_read_bytes).
{ intros[W|(_ & Bad)];[exact(funded_writer_byte _ W A B Not60 D)|exfalso;exact(Safe _ Bad)]. }
destruct(classical_dec(160<=w2n op<=164 /\log_ready a bs tx msg fence first))as[(Range & Ready)|Other].
{ destruct(log_read_head start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b op
M B0 U P Root Le EarlierAt Past At Fetch Run Time Origin Live Range Ready)as(I & W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Eq Origin Live No A D B Not60 Self
(fun Range Ready=>Other(conj Range Ready)))as(I & W).
split;[intros Ar H J K L R;exact(I Ar H J K L(Classify R))|
intros Ix Ar H J K L R;exact(W Ix Ar H J K L(Classify R))].
Qed.
End JointSteps.
End Qz2733.

Module Qz2734.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz2733 Qz1f41 Qz1ef2 Qz20cd Qz1f40 Qz1cba Qz1cc4 Qz1f1f Qzd62 Qz160b Qzf43 Qz1c6 Qzf Qz13c1 Qz2a3 Qz7e Qz1 Qzdb.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import Qz5 Qz17 Qz50 Qz2c4.
Local Opaque evaluate guest_table guestAst.

Lemma layout_head_cache (start x:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb:
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first.
Proof.
intros Key (ws & item & L & Work & _ & Placed & _ & Prefix & Gap & _) k K.
change(FLOOKUP(globals x)evm_key_name=Some(ValWord k))in K;rewrite Key in K;injection K as <-.
exists ws,item;split;[exact Work|split].
2:{ exact(cache_frame_eq x (state_frame x) ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl Prefix). }
intros b len [(-> & ->)|Seg].
- destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & Slot & End & _).
pose proof(proj1 Prefix)as(hp & _ & _ & _ & _ & _ & (_ & Ptr) & _ & Below & _).
unfold gas_cell in Ptr;rewrite Slot in Ptr;injection Ptr as ->;left;lia.
- destruct(Gap bs 80 b len (or_introl(conj eq_refl eq_refl)) Seg);[now right|now left].
Qed.
End Qz2734.

Module Qz2735.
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
Import Qzdb Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz2d5 Qz352 Qz1bf Qz2b2 Qze5 Qzd8a Qz45b Qz17 Qz90 Qz10 Qz2e4 Qzef9 Qz7e Qz50 Qz1919 Qz5 Qz1cd2 Qz1cd3 Qzc Qz2cd Qz2d4 Qz152 Qzed0.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

(* The exception handler only needs three globals, independently of
   stack placement or the location of the storage key. *)
Lemma exception_keys_credit {F}(x z:state 64 F) ev rec err rv:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->
has_word x(strlit "err")err ->evaluate(function_body guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur (empty & Empty) Arg Body.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell x ev 64)as[reg]eqn:R;destruct(gas_cell x ev 192)as[spill]eqn:S;destruct(gas_cell x ev 184)as[spent]eqn:P.
pose proof(frame_slot_read x ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R)as Left.
pose proof(frame_slot_read x ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,cell_nat;rewrite R,S.
exact(handler_spendable_bound x z ev rec empty err reg spill spent rv (proj1 M) Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma simple2_credit_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->

let Q:=fun y:state 64 F=>spendable y ev<=spendable a ev /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
spendable y ev<=spendable a ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->active_child out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\spendable out ev<=spendable a ev.
Proof.
intros Live Site Fetch M Fe Gap Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[unfold spendable,cell_nat,gas_cell;now rewrite(f_equal (@memory 64 _) SF:memory y=memory x)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & Cz & _);exact(conj Ez(conj Cz Wz)).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ez|].
split;[rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Cz|].
change(spendable(state_frame out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _ (exception_keys_credit entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec) Qz).
Qed.
End Qz2735.

Module Qz2736.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import Qz209d Qz2098 Qz2097 Qzdb Qz13d2 Qz13cd Qzfad Qz150 Qz46 Qze5 Qz2e3 Qzd8a Qz13a3 Qz4ea Qz5 Qz2ce Qz2cd Qz2d4 Qz2db.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

(* The caller can expand its memory before forwarding gas. Its new length
   must be aligned, but need not equal the original length. The two units
   pay for the additional frame and its possible runnable bit. *)
Theorem launch_credit {F}(s t:state 64 F) ev rec tail origin stack base n child fresh kind msg:
nested_frames origin stack ((ev,rec)::tail) ->current_chain s ev rec tail ->
active_child t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
frame_record child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->
kind<>n2w 0 ->frame_link t fresh ev rec kind msg ->
len_aligned t ev ->len_aligned t child ->
observed_equal s t ev rec ->runnable_bit s ev rec=1 ->
spendable t ev+spendable t child+2<=spendable s ev ->
metered_frame s base n ->aligned_at t base /\exists next,gas_potential t next /\next<=n.
Proof.
intros Nest (Es & Rs & Spill) Et Rt Frame Room Below NZ Link Parent Child Obs On Drop
(Input & e & r & A & C & Al & Ch & Kind).
unfold active_child in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as <-;rewrite Rs in C;injection C as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
split.
- destruct(observed_alignment s t base ev rec Gap Ch Kind Obs)as(Old & Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _ (proj1(proj2 Link)) Parent Old).
unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(Same:chain_weight t tail=chain_weight s tail).
{ apply(total_footprint s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ Nest)) Obs)as End.
assert(N:n=chain_weight s ((ev,rec)::tail)).
{ apply(potential_determined s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh ((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
exists(chain_weight t((child,fresh)::(ev,rec)::tail));split.
+ exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
+ rewrite N.
change(spendable t child+1+runnable_bit t child fresh+
(spendable t ev+1+runnable_bit t ev rec+chain_weight t tail)<=
spendable s ev+1+runnable_bit s ev rec+chain_weight s tail).
assert(Bit:forall f q,runnable_bit t f q<=1)by(intros;unfold runnable_bit;destruct(_ && _)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
Qed.
End Qz2736.

Module Qz2737.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209d Qz2098 Qz2736 Qz2097 Qz20a6 Qz1f55 Qz13d2 Qz13ce Qzfad Qz150 Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qz2e3 Qzd8a Qz113c Qzf Qz17 Qz946 Qz13a3 Qz2c4 Qz90 Qz2ff Qz10 Qz1be8 Qz7e Qz50 Qz2e2 Qz5 Qz1d Qzc Qz2d4 Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Definition launch_result {F}(s t:state 64 F) ev rec:Prop:=
observed_equal s t ev rec /\len_aligned t ev /\
((active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) \/
exists child fresh kind msg,
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
frame_record child /\w2n fresh+104<=w2n child /\w2n child+280<=w2n rec /\
kind<>n2w 0 /\frame_link t fresh ev rec kind msg /\len_aligned t child /\
spendable t ev+spendable t child+2<=spendable s ev).

Lemma launch_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1d.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached Qz1d.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
launch_result en u ev rec) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
pose proof(reached_iteration_dispatch _ _ (dec_clock s)t j pc (proj1 Ms)(reached_root _ _) Run Work NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
assert(Result:launch_result s t ev rec).
{ change(launch_result en (state_frame t) ev rec);rewrite End.
exact(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest (conj E(conj R Spill)) Live Aligned Fetch Call). }
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & msg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
- split.
+ exact(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt (or_intror Len)).
+ intros _ _ _ _ _;exact(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) Pay (proj1 Meter)).
- destruct(launch_credit s t ev rec tail root stack base credit child fresh kind msg Nest (conj E(conj R Spill)) Et Rt FrC Room Below NZ Link Len LenC Obs (Ready ev rec E R) Pay Meter)as(Align & Next).
split;[exact Align|intros _ _ _ _ _;exact Next].
Qed.
End Qz2737.

Module Qz2738.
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
Import Qz472 Qz2735 Qz2737 Qz3 Qz1 Qz2cb Qz2df Qz13d2 Qz13cc Qzfad Qz1bf Qz46 Qz2b2 Qze5 Qzd8a Qz473 Qz17 Qz90 Qz10 Qz7e Qz50 Qz45c Qz1919 Qz5 Qz1cd2 Qzc Qz2d4 Qzed0.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Lemma activation_route op:List.In op [240;241;242;244;245;250] ->
exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(activation_name op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;reflexivity. Qed.

Definition launch_fault {F}(a z:state 64 F) ev rec:Prop:=
active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word z /\observed_equal a z ev rec /\len_aligned z ev /\spendable z ev<=spendable a ev.

Theorem activation_credit_dispatch {F} op main(start a out:state 64 F)ev rec:
List.In op [240;241;242;244;245;250] ->
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_result a y ev rec) ->
(forall h y exn,reached main start (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
launch_fault a y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->launch_result a out ev rec.
Proof.
intros Kind Site Fetch M Fe Gap Success Failed Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(handler_return_gen main start en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(launch_result a (state_frame z) ev rec);rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(handler_exception_gen main start en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Bad:launch_fault a z ev rec)by(change(launch_fault a (state_frame z) ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval)).
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(launch_result a (state_frame out) ev rec);rewrite End.
pose proof(proj1(proj2 Fe))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split.
+ intros p Hit;rewrite <- (Obs p Hit);apply Words;split;[|exact(proj2 Hit)].
intros i I;apply separated_live_slot;[exact(observation_outside ev rec p Gap (proj1 Hit))|lia|cbn[List.In]in I;lia].
+ split.
* refine(len_aligned_keep z u ev Len _);apply Words.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* left;change(active_child u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\spendable u ev<=spendable a ev).
unfold active_child;rewrite !Keys by(cbn;auto).
exact(conj Ez(conj Cz(N.le_trans _ _ _ (exception_keys_credit entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec) Pay))).
Qed.
End Qz2738.

Module Qz2739.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2738 Qz2737 Qz2097 Qz1f55 Qz3 Qz13ce Qzfad Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qz473 Qz113c Qzf Qz17 Qz946 Qz13a3 Qz90 Qz2ff Qz10 Qz7e Qz50 Qz5 Qz1d Qzc Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Theorem activation_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1d.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
List.In(w2n b)[240;241;242;244;245;250] ->
(forall en u root stack ev rec tail,
reached Qz1d.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
forall h y r,reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,y) ->
clock t<=clock y ->
match r with
| Some(panSem.Return _) =>launch_result en y ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->launch_fault en y ev rec
| _ =>True
end) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run Bank Arena Meter Limit Work NC Pc Fetch Kind Rule.
refine(launch_meter_event start s t base credit j pc b M At On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
specialize(Rule en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call).
refine(activation_credit_dispatch (w2n b) frame_dispatch_call en en u ev rec Kind (reached_root _ _)
Fe (path_mapped _ _ _ _ M Caller) Fr Gap _ _ Call).
- intros h y r Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Call Eval))).
- intros h y exn Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Call Eval)) eq_refl).
Qed.
End Qz2739.

Module Qz273a.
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
Import Qz1d80 Qz1d7f Qz1d7c Qzd62 Qz1 Qze7e Qzfad Qz11da Qz946 Qz90.
Import Qz1cb5 Qz1cd0 Qz1cce Qz21c2 Qz21c4 Qz22b1 Qz225b Qz247f Qz1ebf Qz244c Qz2480 Qzdb Qz3 Qz1cad Qz436 Qz1a85 Qz46 Qz22 Qz11f8 Qzd57 Qz1192 Qz45b Qz1c9a Qzf1e Qzf23 Qz17 Qz19b1 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz1a3 Qz5 Qz1d6a Qz1d Qz13e9 Qz1175 Qz4b.
Import Qz50.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Theorem readable_self_metered input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_selfbalance)h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
transaction_fields_after_record h tx ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(separated_block_account_key bs target \/created_key h bs tx msg fence first target) ->
evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
len_aligned h ev ->rj_inv h ev rec tail l bs tx msg fence first t /\metered_stack h t ev rec.
Proof.
intros D start main Sys AtH Time Order Fields Linked N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys AtH)as Root.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Live0:aligned_stack h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;split;[apply(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee)|apply(metered_phrase balance_fee h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee)];destruct o;exact Good || contradiction. }
pose proof(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(metered_phrase balance_fee h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(indexed_stack_phrase_flow balance_fee h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:gas_cell mid ev 112=Word cm).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid cm 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite (frame_slot_offset ev j) in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached(function_body guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz7e.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(indexed_stack_transfer mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(rj_frame mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Ka:has_word en(strlit "addr")target)by(unfold has_word,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
assert(LL:linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first ev aa ak).
{ exact(proj2(linked_frame_transfer mid en ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(linked_phrase_flow balance_fee h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Ms Fr
(conj(proj1 IS) Linked) Fee Logic.I))). }
assert(Get:rj_inv h ev rec tail l bs tx msg fence first z /\
forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q).
{ destruct TK as[Sep|TK].
{ assert(Mode:lookup_key en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1(proj2 ISe))))Mode)as(Kp & Kb).
split.
- exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Root GetAt) U P Body ltac:(lia) N Ien(proj1 LL)Sponge target Kp Kb Ka Spen SpLo SpRec).
- intros addr0 QLo QHi;exact(get_account_high_k input ctxt s0 k en z v addr0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Root GetAt)(proj1 LL)target Kp Ka Spen QHi QLo U P Body ltac:(lia)). }
pose proof(proj2 IS)as Ix0.
assert(Eq:state_frame en=state_frame mid)by reflexivity.
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame h en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory en=memory mid).
apply(proj2(proj2(stack_phrase_catalog_footprint balance_fee h mid ev rec 2%nat None eq_refl
Ms Fr (proj1(proj1(proj1 Live))) Fee Logic.I))).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:preserves_regions h en bs tx msg fence first).
{ apply(regions_frame h mid en _ _ _ _ _ Eq).
apply(regions_stack balance_fee h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr (proj1 IS) Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(proj2 ISe)as Ix.
pose proof(created_key_regions h en bs tx msg fence first target Rec TK)as KeyE.
destruct(created_key_reads en bs tx msg fence first target KeyE (proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(resident_setter_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys (reached_trans _ _ _ _ _ _ AtH GetAt) U P Time Sponge Order Ix Ka Kp Kb FieldsE Fr LL Spen ltac:(lia) Body)
as(Iz & LinkedZ & _ & Protected & Pass & Marks & Words).
pose proof(protected_chain en z h root stack ev rec tail l bs tx msg fence first sp N Ien Spen SpLo SpRec Protected Pass Words)as Jz.
exact(conj Jz(proj1(Protected sp Spen))). }
destruct Get as(Lz & High).
assert(Z:metered_stack h z ev rec).
{ apply(metered_fields h en z ev rec (metered_data h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold gas_cell.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply frame_slot_offset;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
apply High;rewrite O;lia. }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as <- <-.
split.
{ eapply(rj_frame fin _ h root stack ev rec tail l bs tx msg fence first N);[reflexivity|].
apply(checked_stack_keep last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 _ eq_refl
(mapped_preserved _ _ _ _ Body Mm) N (rj_frame z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz) Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction. }
refine(metered_data h fin _ ev rec eq_refl _).
pose proof(metered_data h z last ev rec eq_refl Z)as Last.
apply(metered_chain h last fin ev rec Last).
apply(metered_phrase balance_tail last fin ev rec 3 o selfbalance_tail_checked (mapped_preserved _ _ _ _ Body Mm) Fr Gap (proj1 Last) Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz273a.

Module Qz273b.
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
Import Qz1be6 Qz20c9 Qz1d7f Qz20ab Qz20ca Qzd62 Qz1bea Qz3 Qz1cad Qz126 Qz1403 Qz436 Qzfad Qz1bf Qz11f8 Qz20cb Qz1192 Qz45b Qz13ff Qz1c9a Qz17 Qz946 Qz13a3 Qz90 Qz2ff Qz60f Qz10 Qz45e Qz7e Qz1919 Qz1a3 Qz5 Qz1d6a Qz1d Qzc Qz2d4 Qz18fe Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Import Qz20cc Qz273a Qz22b1 Qz1ebf Qz21c4 Qz21c2 Qz1175 Qzdfe Qzf1e Qzf23 Qzd8a Qzdb Qz50.
Theorem self_meter_site input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
transaction_fields_after_record s tx ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
rj_inv s ev rec tail l bs tx msg fence first s ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->len_aligned s ev ->
bank_words s t ev rec /\len_aligned t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys SiteS TimeSys Order Fields Links N Lim Ptr Tgt Key Live IS Sponge U P Fetch Run Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys SiteS)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Fn:FLOOKUP guest_table selfbalance_name=Some([],(function_body guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Qz20cb.balance_route Fn (reached_root _ _) Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 71))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w 71))=(r,z) ->finish_or_error r ->
bank_words s z ev rec /\metered_stack s z ev rec).
{ intros z r Step Good.
refine(nullary_catalog_dispatch (dispatch_entry s(n2w 71)) z _ _ _
(fun x=>bank_words s x ev rec /\metered_stack s x ev rec) r Qz20cb.balance_route
Qz20cb.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq (B & C);exact(conj(bank_words_data s x y ev rec Eq B)(metered_data s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh & Ch & _).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
assert(K:separated_block_account_key bs target \/created_key h bs tx msg fence first target).
{ destruct Key as[A|A];[now left|right].
refine(created_key_regions s h bs tx msg fence first target _ A).
apply(regions_frame s s h _ _ _ _ _ eq_refl);intros owns H;exists owns;auto. }
assert(F:transaction_fields_after_record h tx).
{ apply(transaction_field_floor_frame s h tx Fields);intros;reflexivity. }
pose proof(proj2(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl (conj(proj1 IS) Links)))as L.
destruct(readable_self_metered input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D Sys (reached_trans _ _ _ _ _ _ SiteS Hit) TimeSys Order F L N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al)
as((X & _ & Obs) & Meter).
exact(conj(conj(proj1 X)Obs) Meter). }
split;[exact(frame_call_banked s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap (fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End Qz273b.

Module Qz273c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209d Qz2098 Qz20b5 Qz20c9 Qz2097 Qz20a6 Qz20cc Qz20d0 Qz1f55 Qzd62 Qzdb Qz1cad Qz13d2 Qz1403 Qz13ce Qz436 Qzfad Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz11f8 Qz13c1 Qzf43 Qzf Qz17 Qz946 Qz2a3 Qz13a3 Qz2c4 Qz90 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz51 Qz1a3 Qz2e2 Qz5 Qz1d Qzc Qz2d4 Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz113c.

Import Qz20d1 Qz273b Qz20db Qz2733 Qz22b1 Qz21c2 Qz21c4 Qz1ebf Qz1ba9 Qz1ad0 Qz1175.

Section Boundary.
Context (start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.

Definition self_target_at (x:state 64 HostMemory.HostMemory):Prop:=
transaction_fields_after_record x tx /\
forall ev,active_child x ev ->exists cm target,
gas_cell x ev 112=panSem.Word cm /\gas_cell x cm 32=panSem.Word target /\
(separated_block_account_key bs target \/created_key x bs tx msg fence first target) /\
(cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).

Definition after_self_meter:Prop:=
forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch<>Some(ValWord(n2w 71))) \/
cleanup_step(dec_clock x)y j ->
aligned_at y base /\uncovered_debit x y credit.

Theorem self_meter_boundary input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<clock x ->self_target_at x) ->
after_self_meter ->boundary_meter start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W & Bad)];[apply Other;now right|].
destruct(classical_dec(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))))as[F71|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as <-;exact No. }
rewrite Fetch in F71;rename F71 into Code.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & C) & _) & _ & Joint).
destruct(Targets x Prefix On ltac:(lia))as(Fields & TargetsX).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) en Frame Joint)
as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(TargetsX ev (proj1(proj1 Live)))as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
assert(Key:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(created_key_regions x en bs tx msg fence first target _ A).
apply(regions_frame x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
assert(F:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame x en tx Fields);intros;unfold gas_cell;now rewrite Mem. }
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Hit.
rewrite Equal in Caller,M,Sys,U,P.
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
pose proof(eq_trans Fe Code)as Fee.
exact(self_meter_site input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold gas_cell;rewrite Mem;exact Ptr)
ltac:(unfold gas_cell;rewrite Mem;exact Tgt) Key (conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix) Sponge U P Fee Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Boundary.
End Qz273c.

Module Qz273d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209d Qz2098 Qz20b5 Qz20c9 Qz2097 Qz20a6 Qz20cc Qz20d0 Qz1f55 Qzd62 Qzdb Qz1cad Qz13d2 Qz1403 Qz13ce Qz436 Qzfad Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz11f8 Qz13c1 Qzf43 Qzf Qz17 Qz946 Qz2a3 Qz13a3 Qz2c4 Qz90 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz51 Qz1a3 Qz2e2 Qz5 Qz1d Qzc Qz2d4 Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz113c.

Import Qz20d1 Qz273b Qz20db Qz2733 Qz22b1 Qz21c2 Qz21c4 Qz1ebf Qz1ba9 Qz1ad0 Qz1175.

Import Qz273c Qz20fe Qz20cd.
Section Funding.
Context (start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition cut_heads (Extra:state 64 HostMemory.HostMemory->Prop) cut:Prop:=
forall z,Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->cut<clock z ->
Extra z /\self_target_at bs tx msg fence first z /\
sload_head_cache start (state_frame z) bs pl rows n bo arr tx log builder msg fence first.

Definition layout_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->past_meter head cut ->
cut_heads Extra cut /\
(cut_heads Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->after_self_meter start head prev bs tx) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
funded_reads bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem layout_funding_sound Extra lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
layout_funded_steps Extra lower ->
funded_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Steps cut Le Before.
split.
- intro Meter.
assert(Older:Earlier(cut+1)).
{ intros z Pr On High;exact(Before z Pr On ltac:(lia)). }
destruct(Steps (cut+1) ltac:(lia) Older Meter)as(Heads & Next).
split.
+ left;intros x y en u Pr On Run Active Time Site Fetch Call Later.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
exact(proj2(proj2(Heads x Pr On ltac:(lia)))).
+ exact(self_meter_boundary start head cut bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge U P Le Before
(fun z Pr On High=>proj1(proj2(Heads z Pr On High))) (proj1(Next Heads)cut eq_refl Le)).
- intro Meter;destruct(Steps cut Le Before Meter)as(Heads & Next).
exact(proj2(Next Heads)).
Qed.
End Funding.
End Qz273d.

Module Qz273e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz2098 Qz2097 Qzfad Qzd8a Qze5 Qz941 Qzeea Qz950 Qz13cc Qz13cd Qz13d2 Qzdb Qz46.
Open Scope N_scope.

Import Qz209d Qz150.




Theorem pop_alignment {F}(s t:state 64 F) base credit ev rec parent prev kind msg:
metered_frame s base credit ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent prev kind msg ->kind<>n2w 0 ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->gas_cell t parent 32=gas_cell s parent 32 ->
aligned_at t base.
Proof.
intros(_ & e & r & A & C & Al & Ch & Kind) E R (Parent & Prev & Tag & _) Nonzero At Rt Keep Same.
unfold active_child in A,E;rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
assert(P0:gas_cell s rec 0=panSem.Word parent)by(unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact Parent).
destruct Ch as[|rec ev p v _ _ _ Gap _ P V L Tail].
- rewrite Kind in Tag;injection Tag as Eq;exfalso;apply Nonzero;symmetry;exact Eq.
- rewrite P0 in P;injection P as <-;rewrite Prev in V;injection V as <-.
exists parent,prev;split;[exact At|split;[exact Rt|split]].
+ exact(len_aligned_keep s t parent L Same).
+ exact(observed_alignment s t base parent prev Gap Tail Kind Keep).
Qed.
End Qz273e.

Module Qz273f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13d2 Qz13cd Qz46 Qz2e3 Qzd8a Qz13a3 Qz4ea Qz5 Qz2ce Qz2cd Qz2d4 Qz2db.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Import Qz273e Qz2098 Qz2097 Qzdb Qz150 Qz1c53.

(* A returning child contributes one unit even when its runnable bit is zero.
   This pays for the parent's runnable bit becoming set on return. *)
Theorem pop_meter {F}(s t:state 64 F) child top ev rec tail origin stack base n:
nested_frames origin stack ((ev,rec)::tail) ->
current_chain s child top ((ev,rec)::tail) ->metered_frame s base n ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->gas_cell t ev 32=gas_cell s ev 32 ->
spendable t ev<=spendable s ev+spendable s child ->
aligned_at t base /\uncovered_debit s t n.
Proof.
intros Nest (Es & Rs & Stack) Meter Et Rt Obs Len Drop.
assert(Links:exists kind msg,frame_link s top ev rec kind msg /\kind<>n2w 0 /\
spill_chain s ev rec ((ev,rec)::tail)).
{ inversion Stack;subst.
match goal with H:spill_chain s ?p ?r ((ev,rec)::tail) |- _ =>
destruct(Qz1c53.spill_head s p r _ H)as(rest & E);injection E as A B C;subst
end.
do 2 eexists;split;[eassumption|split;assumption]. }
destruct Links as(kind & msg & Link & Nonzero & Spill).
split;[exact(pop_alignment s t base n child top ev rec kind msg Meter Es Rs Link Nonzero Et Rt Obs Len)|].
intros _ _ _ _ _.
destruct(nested_frame_geometry _ _ _ Nest)as((_ & Gap & _) & _).
assert(High:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(Same:chain_weight t tail=chain_weight s tail).
{ apply(total_footprint s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(transport_spill_links s t ev rec _ _ Spill (proj1(nested_link_cells _ _ _ _ _ Nest)) Obs)as End.
assert(N:n=chain_weight s ((child,top)::(ev,rec)::tail)).
{ apply(potential_determined s);[exact(proj1 Meter)|exists child,top,((child,top)::(ev,rec)::tail);auto 8]. }
assert(P:gas_potential t(chain_weight t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(chain_weight t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+runnable_bit t ev rec+chain_weight t tail<=
spendable s child+1+runnable_bit s child top+(spendable s ev+1+runnable_bit s ev rec+chain_weight s tail)).
assert(Bit:runnable_bit t ev rec<=1)by(unfold runnable_bit;destruct(_ && _)%bool;lia).
lia.
Qed.
End Qz273f.

Module Qz2740.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13d2 Qz13cd Qz46 Qz2e3 Qzd8a Qz13a3 Qz4ea Qz5 Qz2ce Qz2cd Qz2d4 Qz2db.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Import Qz273e Qz2098 Qz2097 Qzdb Qz150 Qz1c53.

Import Qz273f Qz1a6b Qz1f55 Qze5 Qz4b Qz13ce Qz13cc Qzef9.

Lemma epilogue_pop_meter {F}(start s en t:state 64 F) child top ev rec tail base n:
banked_buffer_head start s ->current_chain s child top ((ev,rec)::tail) ->
metered_frame s base n ->epilogue_protected s en ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal en t ev rec ->gas_cell t ev 32=gas_cell en ev 32 ->
spendable t ev<=spendable en ev+spendable en child ->
aligned_at t base /\uncovered_debit s t n.
Proof.
intros(c & r & frames & root & stack & Live & Nest & Ch & _) Current Meter (High & _) Et Rt Watch Len Paid.
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold active_child in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(chain_determined s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(proj1(nested_frame_geometry _ _ _ Nest)))as Child.
pose proof(proj1 Child)as Start.
inversion Nest;subst.
match goal with Old:nested_frames _ _ ((ev,rec)::tail) |- _ =>
pose proof Old as Parents end.
destruct(nested_frame_geometry _ _ _ Parents)as((Parent & Gap & _) & _).
pose proof(proj1 Parent)as Lo;pose proof(proj1(proj2 Parent))as Hi.
change scratchEnd with 2965299200 in Hi.
change(w2n heap_limit)with scratchStart in High.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:forall p,frame_record p ->forall i,i<=192 ->gas_cell en p i=gas_cell s p i).
{ intros p (A & B & _) i I;change scratchEnd with 2965299200 in B.
unfold gas_cell;apply High;rewrite frame_slot_offset by lia;lia. }
assert(Spend:forall p,frame_record p ->spendable en p=spendable s p).
{ intros p Fp;unfold spendable,cell_nat;rewrite (Cells p Fp 64 ltac:(lia)),(Cells p Fp 192 ltac:(lia));reflexivity. }
refine(pop_meter s t _ _ _ _ _ _ _ base n Parents Current Meter Et Rt _ _ _).
- intros a (Obs & Diff);rewrite(Watch a(conj Obs Diff));apply High.
destruct Obs as[(i & I & ->)|Above];[rewrite frame_slot_offset by lia|];lia.
- rewrite Len;apply Cells;[exact Parent|lia].
- rewrite (Spend ev Parent),(Spend _ Child) in Paid;exact Paid.
Qed.
End Qz2740.

Module Qz2741.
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


Import Qz245d Qz2cd Qz2d4 Qz2e4 Qz2d5 Qz152 Qz126 Qz5f Qz1 Qz3.
Lemma exception_slot_credit {F}(x z:state 64 F) ev rec err rv:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->active_child x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->
has_word x(strlit "err")err ->evaluate(function_body guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur (empty & Empty) Arg Body.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell x ev 64)as[reg]eqn:R;destruct(gas_cell x ev 192)as[spill]eqn:S;destruct(gas_cell x ev 184)as[spent]eqn:P.
pose proof(frame_slot_read x ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R)as Left.
pose proof(frame_slot_read x ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,cell_nat;rewrite R,S.
exact(handler_spendable_bound x z ev rec empty err reg spill spent rv (proj1 M) Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.


Lemma caught_meter (s t:S) p r:
mapped s ->startup_stack t p r ->frame_record p ->w2n r+104<=w2n p ->
evaluate(child_catch,s)=(None,t) ->
gas_cell t p 32=gas_cell s p 32 /\spendable t p<=spendable s p.
Proof.
intros Ms (Ev & Cur & (ew & Empty) & _) Fr Gap Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en p)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
split.
- destruct(exception_frame_keys en u p r err rv [] eq_refl Ms E A C Fr Gap eq_refl Body)as(_ & High).
unfold gas_cell;apply High;split.
+ intros i I Eq;apply offset_equal in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(exception_slot_credit en u p r err rv Ms Fr Gap A C E eq_refl Body).
Qed.

Import Qz2740 Qz1a6b Qz1f55 Qz2097 Qz2098 Qz2e3.

Theorem saved_pop_meter (start s en z t:S) child top p r tail base n bs tx msg fence first:
banked_buffer_head start s ->current_chain s child top ((p,r)::tail) ->
metered_frame s base n ->epilogue_protected s en ->
w2n msg+176<=scratchStart ->mapped z ->driver_stack_placed t ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit en z p r bs tx msg fence first ->
gas_cell z p 32=gas_cell en p 32 ->spendable z p<=spendable en p+spendable en child ->
aligned_at t base /\uncovered_debit s t n.
Proof.
intros Bank Current Meter Protection Low M St End Exit Len Paid.
destruct(saved_exit_suffix en z t p r bs tx msg fence first Low M St End Exit)as((Live & Obs & _) & _).
pose proof Live as(A & C & _).
assert(Tail:gas_cell t p 32=gas_cell z p 32 /\spendable t p<=spendable z p).
{ change(gas_cell(state_frame t)p 32=gas_cell(state_frame z)p 32 /\
spendable(state_frame t)p<=spendable(state_frame z)p).
destruct End as[Eq|(h & u & H & Run & U)];[rewrite Eq;split;reflexivity|].
destruct St as(v & b & Fr & _ & Gap & V & B & _);unfold active_child in V,A.
rewrite A in V;injection V as <-;rewrite C in B;injection B as <-.
assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u p r)by(change(startup_stack(state_frame u)p r);now rewrite <-U).
rewrite U,<-H;exact(caught_meter h u p r Mh L Fr Gap Run). }
exact(epilogue_pop_meter start s en t child top p r tail base n Bank Current Meter Protection A C Obs
(eq_trans(proj1 Tail)Len)(N.le_trans _ _ _ (proj2 Tail) Paid)).
Qed.
End Qz2741.

Module Qz2742.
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

Import Qz2098 Qz2741 Qz2216 Qz1979 Qz2097 Qz1a55 Qz1a6b Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz13d6 Qz34d Qz25f Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qz7e Qz50 Qz5 Qz2d4.
Import Qz44c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem cleanup_meter (x y:S) base credit j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->banked_buffer_head start y ->metered_frame x base credit ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
saved_exit en z p r bs tx msg fence first /\gas_cell z p 32=gas_cell en p 32 /\
spendable z p<=spendable en p+spendable en child) ->
aligned_at y base /\uncovered_debit x y credit.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Next Meter Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(St:driver_stack_placed y).
{ destruct Next as(c & d & rest & rt & st & V & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists c,d;exact(conj Fr(conj(executing_stack_floor y c d V)(conj Gap(proj1 V)))). }
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Exit & Len & Pay).
exact(saved_pop_meter start x en z y child rec p r tail base credit bs tx msg fence first Bank (proj1 Parent)
Meter Protection Small (mapped_preserved _ _ _ _ Call Me) St (or_introl(eq_trans End Back)) Exit Len Pay).
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_intror(ex_intro _ exn eq_refl)))as(Exit & Len & Pay).
refine(saved_pop_meter start x en z y child rec p r tail base credit bs tx msg fence first Bank (proj1 Parent)
Meter Protection Small (mapped_preserved _ _ _ _ Call Me) St _ Exit Len Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz2742.

Module Qz2743.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209d Qz2098 Qz20b5 Qz20c9 Qz2097 Qz20a6 Qz20cc Qz20d0 Qz1f55 Qzd62 Qzdb Qz1cad Qz13d2 Qz1403 Qz13ce Qz436 Qzfad Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz11f8 Qz13c1 Qzf43 Qzf Qz17 Qz946 Qz2a3 Qz13a3 Qz2c4 Qz90 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz51 Qz1a3 Qz2e2 Qz5 Qz1d Qzc Qz2d4 Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz113c.
Import Qz228a Qz2da Qz46 Qz13cd Qz13cc Qz13be Qze5.
Lemma sstore_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1d.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached Qz1d.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
en=frame_call_state(before_selection(dec_clock s))pc ->
(active_child u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
(forall watch,sstore_word ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
handler_outside ev rec watch ->memory u watch=memory en watch)) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
pose proof(reached_iteration_dispatch _ _ (dec_clock s)t j pc (proj1 Ms)(reached_root _ _) Run Work NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest (conj E(conj R Spill)) Live Aligned Fetch Call eq_refl)as((Eu & Ru & Pay) & Watch).
assert(Et:active_child t ev)by(unfold active_child;now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Live))as(e & r & V & K & _ & Low & _).
rewrite R in K;injection K as <-;exact Low. }
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:observed_equal s t ev rec).
{ intros a (A & D);rewrite(f_equal (@memory 64 _)End:memory t=memory u).
assert(Band:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct A as[(i & I & ->)|Hi];[rewrite frame_slot_offset by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite frame_slot_offset in Band by lia;lia. }
split.
- refine(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(len_aligned_keep s t ev Aligned);rewrite(f_equal (@memory 64 _)End:memory t=memory u).
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(apply frame_slot_offset;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]];
intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !frame_slot_offset in Eq by lia;lia.
- intros _ _ _ _ _.
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) _ (proj1 Meter)).
change(spendable(state_frame t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Qz2743.

Module Qz2744.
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
Import Qz472 Qz1ef3 Qz1d6e Qz3 Qz1 Qz1a85 Qz1bf Qze5 Qzd57 Qz45b Qz17 Qz90 Qz10 Qzef9 Qz7e Qz50 Qz51 Qz1919 Qz5 Qz1cd2 Qzc.
Import Qz9fd.
Import Qz2df Qz2da Qz1bed Qzed0.
Import Qzd8a Qzdb Qz2d5 Qz2e4 Qz2cd Qz2d4 Qz152 Qz5f Qz126.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma exception_stack_credit {F}(x z:state 64 F) ev rec err rv:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack x ev rec ->
has_word x(strlit "err")err ->evaluate(function_body guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap (Ev & Cur & (empty & Empty) & _) Arg Body.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell x ev 64)as[reg]eqn:R;destruct(gas_cell x ev 192)as[spill]eqn:S;destruct(gas_cell x ev 184)as[spent]eqn:P.
pose proof(frame_slot_read x ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R)as Left.
pose proof(frame_slot_read x ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,cell_nat;rewrite R,S.
exact(handler_spendable_bound x z ev rec empty err reg spill spent rv (proj1 M) Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma sstore_meter_call {F} main(start a out:state 64 F)ev rec:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body guestFn_op_sstore)h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\spendable y ev<=spendable h ev) ->
evaluate(frame_dispatch_call,a)=(None,out) ->
active_child out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\
spendable out ev<=spendable a ev.
Proof.
intros Site Fetch M Fe Gap Body Call.
set(en_d:=dispatch_entry a(n2w 85)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,state_frame y=state_frame x ->
startup_stack x ev rec /\spendable x ev<=spendable a ev ->
startup_stack y ev rec /\spendable y ev<=spendable a ev).
{ intros x y SF (St & Mem);split;[exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St)|].
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal (@memory 64 _) SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\spendable z ev<=spendable a ev).
2:{ destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as((V & R & _) & B);exact(conj V(conj R B)).
- destruct(Transfer z _ Run eq_refl)as(Stack & Az).
pose proof(mapped_preserved _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Stack as(Ev & Cur & Empty & _).
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fe Gap Arg Act)as(Keys & _).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ev|].
split;[rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Cur|].
change(spendable(state_frame out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _ (exception_stack_credit entry u ev rec err v Mz Fe Gap Stack Arg Act) Az). }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);change(startup_stack y ev rec /\spendable y ev<=spendable(state_frame en_d)ev);rewrite <-Eq;exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);change(startup_stack y ev rec /\spendable y ev<=spendable(state_frame en_d)ev);rewrite <-Eq;exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End Qz2744.

Module Qz2745.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d6f Qz3 Qz2a5 Qz16f5 Qze5 Qz2bf Qz1688 Qz45b Qz1ca7 Qz17 Qzed4 Qz48b Qz7e Qz5 Qz13e9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2149 Qz228a Qz1d7f Qz1d7c Qz1 Qz2cd Qz46 Qzfad Qz48a Qz2d8 Qz48d Qz2d4 Qzdb Qzd8a Qz196 Qz4af Qz945 Qz944 Qz1c9a Qz946 Qz1bdc Qz51 Qz50 Qz461.
Import SourceSemantics.
Import list.

Lemma entered_state_amount {F}(s:state 64 F) f xs p ls rt:
code s=guest_table ->(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
Qz7e.entry_call s f xs p ls rt ->
exists amount,has_word(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names (vs & Args & L & Tick).
assert(Fn:exists b,FLOOKUP guest_table f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(function_body guestFn_credit_state_gas_refund)|exists(function_body guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:K in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in K as(_ & K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst end.
match goal with H: _=shape_of ?arg |- _=>destruct(shaped_one arg (eq_sym H)) as[w ->];exists w;reflexivity end.
Qed.

Lemma state_fee_meter {F}(x z:state 64 F) ev f args p ls rt r:
mapped x ->frame_record ev ->active_child x ev ->
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Kind En Run Flow.
pose proof(proj1 M)as C.
destruct(entered_state_amount x f args p ls rt C Kind En)as(w & A).
set(en:=set_locals ls(dec_clock x))in *.
destruct(gas_cell en ev 64)as[reg]eqn:R;destruct(gas_cell en ev 72)as[bank]eqn:B;destruct(gas_cell en ev 192)as[spill]eqn:S.
pose proof(frame_gas_slot_access en ev M Fr)as Dom.
destruct Kind as[->| ->].
+ assert(Q:evm_quiet_fn(strlit "credit_state_gas_refund")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Q En Run Flow)as(v & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En credit_lookup)as ->.
exact(refund_cannot_mint_credit en z ev reg bank spill w v C Ev A Dom (conj R(conj B S)) Run).
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1ca7.charge_lookup)as ->.
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
* exact(saturated_charge_credit en z ev reg bank spill w ret C Ev A Dom (conj R(conj B S)) Run).
* change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(state_charge_exception_unchanged en z _ C Run)as Eq.
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
Qed.

Import Qzef9 Qz1d7e Qz2ff Qz31f Qz1a3 Qz100d.
Lemma sstore_frame_meter {F}(x z:state 64 F) ev rec site f args p ls rt r:
mapped x ->frame_record ev ->startup_stack x ev rec ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
calls_here site f args ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Stack Name Here En Run Flow.
assert(Cases:(neutral_stack_call f=true \/f=strlit "charge_gas") \/
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas")).
{ apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left;left|left;right|left;left|right;left|right;right];reflexivity. }
destruct Cases as[[T| ->]|T].
- pose proof(proj2(neutral_stack_invocation site x ev rec (spendable x ev) M Fr site f args T Here
x p ls rt r z (reached_root _ _) (conj Stack eq_refl) En Run Flow))as Eq;now rewrite Eq.
- exact(charge_nonincrease x z ev args p ls rt r M Fr (proj1 Stack) En Run Flow).
- exact(state_fee_meter x z ev f args p ls rt r M Fr (proj1 Stack) T En Run Flow).
Qed.
End Qz2745.

Module Qz2746.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz2148 Qz214a Qz2168 Qz228a Qz2169 Qz109f Qz3 Qze5 Qz4c Qz2bf Qz45b Qz45f Qz195d Qz17 Qz946 Qz2ff Qz945 Qzef9 Qz31f Qz7e Qz50 Qz51 Qz1233 Qz5 Qz100d.
Import Qz2149 Qz22b5 Qz119b.
Import Qz46 Qz2745 Qz1d7e Qz2cd Qz2d4 Qzdb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_leaf_credit_word {F}(h x z:state 64 F) ev q r watch:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
sstore_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->watch<>(ev+n2w 96)%w ->memory z watch=memory x watch.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Theorem sstore_meter_flow {F}(h t:state 64 F) ev rec r lower sp:
scratch_value sp(globals h) ->
mapped h ->frame_record ev ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->scratch_value sp(globals x) ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec /\memory z watch=memory x watch) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec /\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Write Init Run Good Time.
set(P:=fun x:state 64 F=>scratch_value sp(globals x) /\startup_stack x ev rec /\spendable x ev<=spendable h ev).
enough(P t)by exact(proj2 H).
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Ptr(conj Init (N.le_refl _))) Run _).
- intros x y Mx Eq D B (Sx & St & Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(startup_stack_data x y ev rec Eq St)|unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L (Sx & Px & Old) Body Flow.
split;[rewrite(proj1(sstore_leaf_heap h x z ev q o (proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(sstore_leaf_stack h x z ev rec q o (proj1 M)(proj1 Px)Fr Check L Body Flow Px)|].
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply(sstore_leaf_credit_word h x z ev q o _ (proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !frame_slot_offset in E by lia;lia. }
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L (Sx & Px & Old) En Body Flow.
unfold P.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(startup_stack_data x z ev rec Eq Px)|unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory x)].
+ split;[rewrite(proj1(sstore_frame_call x z ev f args body ls rt o Mx Fr (proj1 Px) Gas En Body Flow));exact Sx|].
split;[|exact(N.le_trans _ _ _ (sstore_frame_meter x z ev rec site f args body ls rt o Mx Fr Px Gas Here En Body Flow) Old)].
exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(write_scratch x z sp f args body ls rt v Mx W Sx En Body)|].
assert(Keep:forall i,i=64 \/i=192 ->startup_stack z ev rec /\gas_cell z ev i=gas_cell x ev i).
{ intros i I;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(Write (ev+n2w i)%w ltac:(lia) ltac:(lia) site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)). }
destruct(Keep 64 ltac:(auto))as(Stack & Reg);split;[exact Stack|].
rewrite(spendable_fields x z ev Reg (proj2(Keep 192 ltac:(auto))));exact Old.
- destruct r;exact Good || contradiction.
Qed.
End Qz2746.

Module Qz2747.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2168 Qz228a Qz216a Qz2746 Qz2cd Qz2d4 Qz1d95 Qzdb Qz3 Qz1710 Qz46 Qze5 Qz1688 Qz45b Qz17 Qza4 Qzef9 Qz31f Qz7e Qz5 Qz100d Qz9ec Qz6b7.
Import Qz119b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).


Theorem sstore_meter_tables {F}(h t:state 64 F) ev rec r lower kb bs sp:
scratch_value sp(globals h) ->
mapped h ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->scratch_value sp(globals x) ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec /\memory z watch=memory x watch) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec /\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Key Fit Room Sk Write Init Run Good Time.
refine(sstore_meter_flow h t ev rec r lower sp Ptr M Fr _ Init Run Good Time).
intros watch High Level site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(block_key_address bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) \/ startup_stack z ev rec /\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C (Sk site x L) NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write watch High Level site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(sstore_stack_cells_keep x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold gas_cell;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qz2747.

Module Qz2748.
Import Qz1aa2 Qzea5.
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
Import Qz214b Qz1f1b Qz1ef2 Qz1cc4 Qz21e4 Qz1efd Qz24a8 Qz22b1 Qz24ab Qz24a4 Qz1f40 Qz22b9 Qz2292 Qz1d7c Qz1efc Qz20fd Qz210f Qz1a55 Qz248f Qz2499 Qz24a0 Qz249a Qz2495 Qz1a59 Qz1a6b Qz1f39 Qz2132 Qz2133 Qz228a Qz22a1 Qz2161 Qz213a Qz1f23 Qz22b7 Qz1d6e Qz1f1f Qz1f22 Qz1f0f Qz1cc1 Qz1f21 Qz1cc2 Qz1f2c Qz1f42 Qz1cc0 Qz2110 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz16f3 Qz1 Qz159 Qz160b Qz2da Qz17e Qz16f6 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qzd8a Qz1ba9 Qz1688 Qzd57 Qz160d Qz1f2a Qzf1e Qz17 Qzdfe Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz31f Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz119b Qz1a3 Qz160c Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz170f Qz1830 Qz8c Qz12b9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qzd8a Qz2744 Qz2747 Qz2d4 Qz24ac.

Theorem created_sstore_credit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
created_key s bs tx msg fence first target ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(sstore_meter_call main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
pose proof(created_key_keep s h bs tx msg fence first target (preserve_reservations_frame s h bs tx msg fence first Eq) Position)as Created.
destruct(proj2(created_key_reads h bs tx msg fence first target Created (read_indexes_state_frame s h bs tx Eq Reads)))
as(hq & item & Pq & Sq & Rq & Wq & Q).
assert(BlockKey:readable_block h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
refine(sstore_meter_tables h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(readable_sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(readable_sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(readable_original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(readable_original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(readable_block_frame x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(readable_located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(created_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(created_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Created PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as((Gx & Rx & Ix & _) & Pre).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(created_key_keep h c bs tx msg fence first target
(preserve_reservations_trans h x c bs tx msg fence first (Pre (mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx))
(preserve_reservations_frame x c bs tx msg fence first eq_refl)) Created)as Kc.
exact(created_set_storage_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Kc (read_indexes_state_frame x c bs tx eq_refl Ix) Addr KeyArg Call Bound
(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En) Fr (startup_stack_frame_eq x c ev rec eq_refl Px) Sx BelowSp High).
Qed.
End Qz2748.

Module Qz2749.
Import Qz1aa2 Qzea5.
Import Qz9e3 Qz891.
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
Import Qz472 Qz214b Qz1ef2 Qz1cc4 Qz21e4 Qz1f40 Qz22a2 Qz2292 Qz22a3 Qz1d7c Qz1efc Qz20fd Qz210f Qz228f Qz1a55 Qz1a6b Qz22a8 Qz22b4 Qz1f39 Qz2132 Qz2133 Qz228a Qz22a1 Qz2139 Qz2161 Qz2122 Qz213a Qz1f23 Qz22b7 Qz22b8 Qz1d6e Qz1f1f Qz1cc1 Qz1f42 Qz2110 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qz160b Qz2df Qz2da Qz16f6 Qz16f9 Qz1710 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qzd8a Qz1ba9 Qz1688 Qzd57 Qz160d Qz45b Qzf1e Qz17 Qz90 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz10 Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz115a Qz50 Qz51 Qz1919 Qz1a3 Qz160c Qz5 Qz1cd2 Qz100d Qz1d Qzc Qz9ec Qz6b7 Qzed0 Qz1830 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Qzd8a Qz2744 Qz2747 Qz2d4 Qz22b9.

Theorem located_sstore_credit input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
remaining_links s tx ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
target_slot_safe ev cm kb ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(w2n target+27<=w2n bs+80 \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(sstore_meter_call main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(ArgsKeys:forall x,state_frame x=state_frame s ->beacon_state h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
read_indexes x bs tx ->account_key_phase true x tx target /\account_block_key x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(located_storage_keys x bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx))) Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh (read_indexes_state_frame s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
refine(sstore_meter_tables h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px Sx En Call Bound.
- destruct(proj2(sstore_prelude_sites h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At))as Mx.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px) Fr Links (Sk _ _ (lreach_reached _ _ _ _ At)) Order Call watch High).
- destruct(sstore_prelude h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_located_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
+ exact(original_storage_word input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Sx High BelowSp
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
-
assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Ch Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(located_original_post input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready (proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia) (fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Called Enter Read Tz) Iu). }
exact(located_current_word input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep PW (cache_placed_eq s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(sstore_write_records input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Safe Ptr Cell BlockKey Ch Sep
Position PW (cache_placed_eq s h ws bs Eq Placed) Loc (proj2(call_records_frame s h tx msg Eq)Marks) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix & _).
destruct(located_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\account_block_key c bs target).
{ pose proof(read_indexes_state_frame x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(located_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc))) Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(sstore_lookup_word input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(selected_stack_word en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right]) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update)as(St & Words).
split;[exact(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish) St)|].
rewrite(f_equal (@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal (@memory 64 _) Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qz2749.

Module Qz274a.
Import Qzea5.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209d Qz2098 Qz20b5 Qz20c9 Qz2097 Qz20a6 Qz20cc Qz20d0 Qz1f55 Qzd62 Qzdb Qz1cad Qz13d2 Qz1403 Qz13ce Qz436 Qzfad Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz11f8 Qz13c1 Qzf43 Qzf Qz17 Qz946 Qz2a3 Qz13a3 Qz2c4 Qz90 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz51 Qz1a3 Qz2e2 Qz5 Qz1d Qzc Qz2d4 Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz113c.

Import Qz20d1 Qz273b Qz20db Qz2733 Qz22b1 Qz21c2 Qz21c4 Qz1ebf Qz1ba9 Qz1ad0 Qz1175.

Import Qz273c Qz2743 Qz1f41 Qz21ae Qz1a55 Qz1a6b Qz1f42 Qz21e4 Qz2292 Qz2748 Qz24ac Qz2749 Qz22b9 Qz228a Qz2da Qz160b Qz46 Qze5 Qz1d7c Qz1830 Qz9ec Qzd57 Qzf1e Qz115a Qz437.
Section Boundary.
Context (start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.


Definition store_head_at (x:state 64 HostMemory.HostMemory):Prop:=
remaining_links x tx /\
(exists cell dir floor packet stop,
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
w2n log<=floor) /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.

Definition after_store_meter:Prop:=
forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut+1 ->banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration (dec_clock x)=Some j ->
sload_pending(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch<>Some(ValWord(n2w 71))) \/
cleanup_step(dec_clock x)y j ->
( (forall pc,eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch<>Some(ValWord(n2w 85))) \/
cleanup_step(dec_clock x)y j) ->
aligned_at y base /\uncovered_debit x y credit.

Theorem store_meter_boundary input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->
input_nibble_order start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo (cut+1) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<clock x ->self_target_at bs tx msg fence first x /\store_head_at x) ->
after_store_meter ->after_self_meter start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W & Bad)];[apply Other;now right|].
destruct(classical_dec(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 85))))as[F85|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as <-;exact No. }
rewrite Fetch in F85;rename F85 into Code.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_ & _ & Joint).
destruct(Targets x Prefix On ltac:(lia))as((_ & TargetsX) & Marks & (cell & dir & floor & packet & stop & Gx & Low) & kb & Kpl & KeyX & Layout).
refine(sstore_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call _.
destruct(joint_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) en Frame Joint)
as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1 Live)as(E & R & _).
unfold active_child in E.
pose proof St as(E' & R' & _).
rewrite <-(f_equal (@globals 64 _) Frame:globals en=globals x) in E,R;unfold active_child in E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(TargetsX ev (proj1(proj1 Live)))as(cm & target & Ptr & Tgt & TK & Place).
assert(Safe:target_slot_safe ev cm kb).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;change(w2n hp<=scratchStart)in Hi.
destruct Place as[->|High];unfold target_slot_safe;[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia)|];lia. }
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
assert(Key:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(created_key_regions x en bs tx msg fence first target _ A).
apply(regions_frame x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Hit.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Frame Gx)as Ge.
pose proof(proj2(call_records_frame x en tx msg Frame)Marks)as Me.
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Frame Layout)
as(ws & cache & items & Work0 & PW & Placed & Location & Init & Sep & Rows).
assert(Align:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
rewrite <-(f_equal (@globals 64 _) Frame:globals en=globals x)in KeyX.
unfold gas_cell in Ptr,Tgt;rewrite <-Mem in Ptr,Tgt.
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
pose proof(eq_trans Fe Code)as Fee.
rewrite Equal in M,Sys,U,P,Nib,Work0.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct Key as[Position|Position];split.
- exact(located_sstore_credit input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(located_sstore_word input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
- exact(created_sstore_credit input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(created_sstore_word input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
Qed.
End Boundary.
End Qz274a.

Module Qz274b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209d Qz2098 Qz20b5 Qz20c9 Qz2097 Qz20a6 Qz20cc Qz20d0 Qz1f55 Qzd62 Qzdb Qz1cad Qz13d2 Qz1403 Qz13ce Qz436 Qzfad Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz11f8 Qz13c1 Qzf43 Qzf Qz17 Qz946 Qz2a3 Qz13a3 Qz2c4 Qz90 Qz2ff Qz60f Qz10 Qz1be8 Qz7e Qz50 Qz51 Qz1a3 Qz2e2 Qz5 Qz1d Qzc Qz2d4 Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz113c.

Import Qz20d1 Qz273b Qz20db Qz2733 Qz22b1 Qz21c2 Qz21c4 Qz1ebf Qz1ba9 Qz1ad0 Qz1175.

Import Qz273c Qz20fe Qz20cd.
Import Qz274a Qz273d Qz1830 Qz9ec Qzd57.
Section Funding.
Context (start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition store_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->after_store_meter start head prev bs tx) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
funded_reads bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem store_funding_sound (Extra:state 64 HostMemory.HostMemory->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n pl ->
input_nibble_order start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall z,Extra z ->store_head_at start head bs pl rows n bo arr tx log buf address msg fence first lo z) ->
store_funded_steps Extra lower ->
funded_steps start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Extract Steps.
refine(layout_funding_sound start head bs pl rows n bo arr tx log buf address msg fence first lo
Extra lower input ctxt s0 k sys D Equal M Sys Path TimeSys ltac:(lia) U P _).
intros cut Le Prev Past.
destruct(Steps cut Le Prev Past)as(Heads & Next).
split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter & Rest);split;[|exact Rest].
intros prev Eq Bound;subst cut.
refine(store_meter_boundary start head prev bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Bound Prev _
(Meter prev eq_refl Bound)).
intros x Pr On Time;destruct(Heads x Pr On Time)as(X & T & _).
exact(conj T(Extract x X)).
Qed.
End Funding.
End Qz274b.

Module Qz274c.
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

Import Qz2098 Qz2741 Qz2216 Qz1979 Qz2097 Qz1a55 Qz1a6b Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz13d6 Qz34d Qz25f Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qz7e Qz50 Qz5 Qz2d4.
Import Qz44c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2742 Qz274a Qz2733 Qz2063 Qz21b3 Qz20db Qz20d0 Qz2729 Qz20b5 Qzf43 Qz2c4 Qzc Qz10 Qz1c2 Qz7f Qz1bf Qz90 Qz5f Qzd8a Qz1911 Qz190e.
Import ListNotations.
Import Qz274b Qz273d Qz20fe Qzd62 Qz13c1 Qz1a3.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).


Definition finish_credit_at (x:S):Prop:=
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
saved_exit en z p r bs tx msg fence first /\gas_cell z p 32=gas_cell en p 32 /\
spendable z p<=spendable en p+spendable en child).

Definition last_writer_bytes:list N:=[240;241;242;244;245;250;255].

Definition final_meter_cases cut:Prop:=
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
metered_head x ->cleanup_step(dec_clock x)y j ->finish_credit_at x) /\
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)last_writer_bytes ->
aligned_at y base /\uncovered_debit x y credit).

Theorem cleanup_cut cut:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) (cut+1) ->
funded_packet_steps start head (cut+1) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut+1<clock x ->
mapped x /\G x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)) ->
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
metered_head x ->cleanup_step(dec_clock x)y j ->finish_credit_at x) ->
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)last_writer_bytes ->
aligned_at y base /\uncovered_debit x y credit) ->
after_store_meter start head cut bs tx.
Proof.
intros Fit Small Before After Low Addr Earlier Pack Heads Finish Writers x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf NoStore.
destruct Pending as[Clean|(NC & pc & b & Pc & Fetch & NE & NS & Bytes & _)].
- destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Earlier x Pr On ltac:(lia))as(Sep & _).
assert(Paid:metered_head x)by(exists base,credit;auto).
pose proof(proj2(Pack x y j Pr On Run Next Time Paid
(separated_tick start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x Sep)
Bank Work (or_introl Clean)(fun H=>proj1 H Clean)(fun H=>proj1 H Clean)))as By.
destruct(Heads x Pr On ltac:(lia))as(M & Gx & (_ & Active) & _).
assert(L:Live x).
{ destruct Bank as(ev & rec & tail & root & stack & ((E & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
exact(cleanup_meter start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y base credit j M Gx L Fit Small Before After Low Addr Bank By Meter Run Next Clean
(Finish x y j Pr On Run Next Time Paid Clean)).
- refine(Writers x y j Pr On Run Next Time Bank Arena base credit Meter Cap Work NC pc b Pc Fetch NE NS _).
destruct NoSelf as[Self|C];[|contradiction].
destruct NoStore as[Store|C];[|contradiction].
destruct Bytes as[A|[A|Rest]];[exfalso;apply(Self pc Pc)|exfalso;apply(Store pc Pc)|exact Rest];
rewrite Fetch;unfold w2w;now rewrite <-A.
Qed.
Definition cleanup_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->final_meter_cases prev) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).


Theorem cleanup_funding_sound (Extra:S->Prop) lower:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,Qzf43.driver_prefix head x ->Extra x ->
mapped x /\G x /\log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)) ->
cleanup_funded_steps Extra lower ->
store_funded_steps start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Extra lower.
Proof.
intros Fit Small Before After Low Addr Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter & Pack & Read);split;[|exact(conj Pack Read)].
intros prev Eq Bound;subst cut.
destruct(Meter prev eq_refl Bound)as(Finish & Writers).
refine(cleanup_cut prev Fit Small Before After Low Addr Earlier Pack _ Finish Writers).
intros x Pr On Time;exact(Extract x Pr (proj1(Heads x Pr On Time))).
Qed.
End Cleanup.
End Qz274c.

Module Qz274d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz1be Qz2226 Qz1d7e Qz2745 Qz109f Qzdb Qz3 Qz352 Qz16f5 Qz46 Qze5 Qz4c Qz2bf Qzd8a Qz1688 Qz45b Qz124 Qz45f Qz1c2b Qz195d Qz17 Qz946 Qz944 Qz2ff Qz4fa Qz945 Qz31f Qz7e Qz50 Qz51 Qz484 Qz1233 Qz5 Qz100d Qz2cd Qz2d4 Qz1a8 Qz1a2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_leaf_credit_word {F}(h x z:state 64 F) ev q r watch:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
destruct_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Lemma frame_credit {F}(x z:state 64 F) ev f args body ls rt o:
mapped x ->frame_record ev ->active_child x ev ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
Qz7e.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(o,z) ->
finish_or_error o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Name En Run Flow.
pose proof(proj1 M)as C.
apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.pop_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame en z ev sp rv Ev Sp Run)as(_ & _ & Words).
unfold spendable,cell_nat,gas_cell;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
+ pose proof(pop_exception_memory en z tag exn C Run)as Eq.
unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory z=memory en).
- exact(charge_nonincrease x z ev args body ls rt o M Fr Ev En Run Flow).
- assert(D:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One)))by(vm_compute;reflexivity).
assert(Q:evm_quiet_fn(strlit "pc_add")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Q En Run Flow)as(v & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(spendable z ev<=spendable en ev).
unfold spendable,cell_nat,gas_cell;rewrite !(fun i I J=>proj1(pc_add_keeps_slot en z ev v i I J Ev Run)) by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
- exact(state_fee_meter x z ev _ args body ls rt o M Fr Ev (or_introl eq_refl) En Run Flow).
- exact(state_fee_meter x z ev _ args body ls rt o M Fr Ev (or_intror eq_refl) En Run Flow).
Qed.

Theorem destruct_meter_flow {F}(h t:state 64 F) ev r lower:
mapped h ->active_child h ev ->frame_record ev ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i) ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h (fun u=>spendable u ev<=spendable h ev) destruct_leaf destruct_calls M _ _ _ destruct_checked r t (N.le_refl _) Run _).
- intros x y _ Eq _ _;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply(destruct_leaf_credit_word h x z ev q o _ C Active Fr Check L Body Flow).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->| ->];discriminate. }
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ exact(frame_credit x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow).
+ apply bool_decide_spec in Mask;subst f.
destruct En as(vs & _ & Look & _);set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs body ls rt Look en z ex (proj1 Mx) Body). }
assert(D:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell en ev i).
{ intros i I;unfold gas_cell;apply(proj2(to_address_masked_writes en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));rewrite frame_slot_offset by lia;lia. }
rewrite(spendable_fields en z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
pose proof(Write site f args x body ls rt v z W L Here En Body ltac:(lia))as Keep.
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- destruct r;exact Good || contradiction.
Qed.
End Qz274d.

Module Qz274e.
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
Import Qz1cb5 Qz1d6c Qz2264 Qz2226 Qz274d Qz2233 Qz24c3 Qz2437 Qz24bb Qz222a Qz228d Qz2260 Qz2282 Qz222b Qz1a44 Qz225b Qz24c9 Qz24c5 Qz24c4 Qz24c7 Qz242d Qz2281 Qz1a59 Qz1f4f Qz24ca Qz1f41 Qz1f42 Qz109f Qzd62 Qzdb Qz3 Qz1 Qz1d59 Qz437 Qz436 Qz1bf Qz46 Qz1b09 Qzd8a Qz22 Qz1ebf Qz1192 Qz45b Qz17 Qz946 Qzdfe Qz13a3 Qz1aa4 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz2d4 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Lemma destruct_high_witness input ctxt initial k main start (h o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached main start frame_dispatch_call o ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n ev<=w2n p ->scratchStart<=w2n p /\w2n ev<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
returning_witness_read_cell q x p.
Proof.
intros D boot Sys Hit U P Site Eq (N & ((Exec & Packet & Bank & Slot) & _) & _) Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(frame_dispatch_call,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(cut_dispatch_arenas boot o lower M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Sys Site) Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
destruct Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(nested_frame_geometry _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(destruct_witness_cell input ctxt initial k h p lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Theorem destruct_high_words input ctxt initial k main start (o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call o ->eval o frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
readable_target bs tx msg fence first o ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p) ->
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame o ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last.
destruct(nested_frame_geometry _ _ _ (proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(destruct_high_witness input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(bal_inv_frame o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(frozen_destruct_warm y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx (bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
exact(Keep addr High).
- destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:lookup_key y bs tx (ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(paid_low_key y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(key_facts_of_lookup y bs tx _ (proj2(proj2 Ty)) Mode)as(Tx & Bl).
exact(header_alive y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx (proj1 Ty) Tx eq_refl High Safe Call).
- destruct(readable_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(readable_getter_watch input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) Mx Tc key
(readable_key_keep x c bs tx msg fence first key (preserve_reservations_frame x c bs tx msg fence first eq_refl) Key)
eq_refl High Safe Call).
- destruct(readable_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.

Theorem destruct_body_credit input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
spendable t ev<=spendable h ev /\gas_cell t ev 32=gas_cell h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(readable_destruct_deletion_input input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w 32)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w 32)%w ltac:(lia)). }
refine(destruct_meter_flow h t ev r lower (path_mapped _ _ _ _ M Hit) Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz274e.

Module Qz274f.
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
Import Qz1d6c Qz274e Qz2735 Qz2217 Qz1a44 Qz24c9 Qz24cf Qz242d Qz1f4f Qz1f41 Qz1f42 Qzd62 Qzdb Qz3 Qz13d2 Qz436 Qz1bf Qz46 Qzd8a Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz5 Qz1d Qz2d4.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Theorem destruct_dispatch_meter input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
gas_cell t ev 32=gas_cell s ev 32 /\observed_equal s t ev rec.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
pose proof(destruct_body_credit input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log)as Pay.
pose proof(proj1(proj1(proj1(proj1(proj2 B)))))as St.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- refine(simple2_credit_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec St Site Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(state_frame s)ev);rewrite <-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+ refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec (ev+n2w 32)%w St Site Fetch Ms Fr Gap _ _ Run)).
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* intros h y r Hit Eq Eval Good.
change(reached main start (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(gas_cell y ev 32=gas_cell(state_frame s)ev 32);rewrite <-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+ destruct(readable_destruct_reserved input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_ & _ & _ & Saved).
destruct(readable_destruct_message_records input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_ & _ & _ & High).
intros p ([(i & I & ->)|Hi] & Diff).
* apply Saved;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
* exact(High p Hi).
Qed.
End Qz274f.

Module Qz2750.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209d Qz2098 Qz2097 Qz20a6 Qz1f55 Qzdb Qz13d2 Qz13ce Qzfad Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzd8a Qz113c Qzf Qz17 Qz946 Qz13a3 Qz2c4 Qz90 Qz2ff Qz10 Qz1be8 Qz7e Qz50 Qz2e2 Qz5 Qz1d Qzc Qz2d4 Qz5f.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Lemma destruct_meter_event {F}(start s t:state 64 F) base credit j pc (b:word 8):
mapped start ->reached Qz1d.entry_call start frame_loop s ->
enters_loop frame_guard s=true ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
banked_buffer_head start s ->guest_arenas s ->metered_frame s base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock s)=Some j ->~cleanup_step(dec_clock s)t j ->
eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached Qz1d.entry_call start frame_dispatch_call en ->reached frame_iteration (dec_clock s) frame_dispatch_call en ->placed_frame_buffer s ev ->state_frame en=state_frame s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->current_chain s ev rec tail ->
executing_stack_state s ev rec ->len_aligned s ev ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->
(active_child u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
gas_cell u ev 32=gas_cell en ev 32 /\observed_equal en u ev rec) ->aligned_at t base /\uncovered_debit s t credit.
Proof.
intros M At On Run (ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _) Arena Meter Limit Work NC Pc Fetch Rule.
destruct(frame_loop_enter s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(reached_iteration_dispatch _ start (dec_clock s)t j pc (proj1 Ms) Iter Run Work NC Pc)as Caller.
destruct(frame_iteration_split(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:len_aligned s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=frame_call_state(before_selection(dec_clock s))pc)in *.
pose proof(reached_iteration_dispatch _ _ (dec_clock s)t j pc (proj1 Ms)(reached_root _ _) Run Work NC Pc)as LocalSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest (conj E(conj R Spill)) Live Aligned Fetch Call)as((Eu & Ru & Pay) & Len & Watch).
assert(Et:active_child t ev)by(unfold active_child;now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal (@globals 64 _)End:globals t=globals u)).
assert(Obs:observed_equal s t ev rec).
{ intros a H;rewrite(f_equal (@memory 64 _)End:memory t=memory u);exact(Watch a H). }
split.
- refine(stationary_alignment s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(len_aligned_keep s t ev Aligned);rewrite(f_equal (@memory 64 _)End:memory t=memory u).
exact Len.
- intros _ _ _ _ _.
destruct(runnable_or_cleanup(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(nested_credit s t ev rec tail root stack credit Nest (conj E(conj R Spill)) Et Rt Obs (Ready ev rec E R) _ (proj1 Meter)).
change(spendable(state_frame t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Qz2750.

Module Qz2751.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1a6b Qz1f55 Qz2e3 Qzd8a Qz13a3 Qz4ea Qz2e4 Qz5 Qz2ce Qz2cd Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.

Lemma epilogue_chain {F}(start s en:state 64 F) child top tail:
banked_buffer_head start s ->current_chain s child top tail ->
scratchStart<=w2n top ->epilogue_protected s en ->
current_chain en child top tail /\separated_records child top tail.
Proof.
intros(c & r & frames & root & stack & Live & Nest & Ch & _) Current Lo (High & Keys & _).
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold active_child in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(chain_determined s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(nested_frame_geometry _ _ _ Nest))as Geo.
split;[|exact Geo].
destruct Current as(Act & Cur & Old).
split;[rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|]].
change(w2n heap_limit)with scratchStart in High.
refine(transport_spill_chain s en _ _ _ _ Old _ High).
intros f I;exact(proj2(parent_cells_above _ _ _ _ Geo Lo f I)).
Qed.
End Qz2751.

Module Qz2752.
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
Import Qz47e Qzdb Qz3 Qz1 Qz46 Qze5 Qzd8a Qz17 Qz47f Qz5 Qz2cd Qz2d4 Qz2d8 Qz64.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Lemma conditional_refund_meter {F}(s t:state 64 F) ev:
mapped s ->frame_record ev ->active_child s ev ->evaluate(refund_if_charged,s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn [refund_if_charged evaluate_body] in Run.
destruct(eval s _) as [[[w]|v|k i]|];try discriminate Run.
destruct(negb _) eqn:B in Run.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;reflexivity. }
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One))) by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (panLang.Const(n2w 183600)) (n2w 183600) _ Fn eq_refl Run)as(r & z & Body & ->).
set(en:=unary_entry s (strlit "amount")(n2w 183600))in *.
destruct(gas_cell en ev 64)as[reg]eqn:R;destruct(gas_cell en ev 72)as[bank]eqn:K;destruct(gas_cell en ev 192)as[spill]eqn:S.
exact(refund_cannot_mint_credit en z ev reg bank spill (n2w 183600) r (proj1 M) Ev eq_refl
(frame_gas_slot_access en ev M Fr)(conj R(conj K S)) Body).
Qed.

Lemma failed_repayment_meter {F}(s t u:state 64 F) parent child:
mapped s ->frame_record parent ->active_child s parent ->has_word s(strlit "child")child ->
w2n child+280<=w2n parent ->evaluate(child_merge_call,s)=(None,t) ->
evaluate(refund_if_charged,t)=(None,u) ->spendable u parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Ev Kid Gap E Refund.
pose proof(mapped_preserved _ _ _ _ E M)as Mt.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fn:FLOOKUP(code s)(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_error,One))) by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (Var Local(strlit "child")) child _ Fn Kid E) as(r & z & B & ->).
set(en:=unary_entry s(strlit "child")child) in *.
assert(K:has_word en(strlit "child")child)by reflexivity.
destruct(child_return_cells en z parent child r Ev K Sep B)as(Gl & Add & Keep).
assert(Ez:active_child z parent)by(unfold active_child;rewrite Gl;exact Ev).
refine(N.le_trans _ _ _ (conditional_refund_meter (set_locals(locals s)z) u parent Mt Fr Ez Refund) _).
change(spendable z parent<=spendable en parent+spendable en child).
destruct(Add 64 (or_introl eq_refl)) as(p & c & P & C & T).
assert(S:cell_nat z parent 192=cell_nat en parent 192).
{ unfold cell_nat,gas_cell;rewrite Keep;[reflexivity|intros i I];intro Eq;apply(proj1(Qz64.offset_equal parent 192 i ltac:(vm_compute;reflexivity) ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity))) in Eq;destruct I as[<-|[<-|[<-|[]]]];discriminate Eq. }
unfold spendable;rewrite S.
assert(L:cell_nat z parent 64<=cell_nat en parent 64+cell_nat en child 64) by(unfold cell_nat;rewrite T,P,C;apply word_add_no_gain).
lia.
Qed.
End Qz2752.

Module Qz2753.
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
Import Qzed7 Qz246c Qz24f2 Qzd62 Qz4f8 Qzdb Qz3 Qz485 Qz120d Qz2be Qz46 Qze5 Qzd8a Qz11f8 Qz45b Qz7 Qz17 Qz961 Qz487 Qz4eb Qzedb Qz47f Qzef9 Qz7e Qz96b Qz1c50 Qzed3 Qz5 Qz2cd Qz2d4 Qz1216.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma push_meter_slots (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest)
Bound (Fit & Side) Width Run Flow i Small.
specialize(Side base cap B Cap);unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
unfold outside_interval;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_meter_slots (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
w2n rec+104<=w2n ev ->return_bank s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_meter_slots en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_meter_slots en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
Section Result.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).

Theorem result_meter (s t:S) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell t ev 32=gas_cell s ev 32 /\spendable t ev=spendable s ev.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(retdata_scratch_keep s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as Scratch.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bu:return_bank u ev rec).
{ apply(return_bank_frame s u ev rec);[|exact Bank].
intros i I;unfold gas_cell;apply Scratch.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;transitivity(gas_cell u ev i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_meter_slots u t _ ev rec r Mu Fr (proj1 Iu) Gap Bu);eassumption.
- unfold gas_cell;apply Scratch.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|].
unfold spendable,cell_nat;rewrite !Keep by auto;reflexivity.
Qed.
End Result.
End Qz2753.

Module Qz2754.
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
Import Qz2752 Qz2753 Qz245d Qz24f4 Qz246c Qz24f2 Qzd62 Qzf0a Qz47e Qzdb Qz3 Qz485 Qz1ac8 Qz1 Qz120d Qz46 Qze5 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz47f Qz10 Qz5 Qzc Qz2cd Qz2d4 Qz479 Qz1ad4 Qz1216.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Theorem failed_arm_meter (s u t:state 64 HostMemory.HostMemory) child parent previous r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
w2n child+280<=w2n parent ->
saved_exit u t parent previous bs tx msg fence first /\
gas_cell t parent 32=gas_cell u parent 32 /\spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above.
split.
{ exact(failed_arm_saved s u t child parent previous r bs pl rows n bo arr tx log buf msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow). }
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:gas_cell c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Word:forall q,scratchStart<=w2n q ->outside_refund parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i J;unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }

destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c t failed_message_result parent previous r
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC End Flow)as(Len & Pay).
rewrite Len,Pay;split.
{ unfold gas_cell;apply Word.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
assert(Na:has_word a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return u a _ _ (Var Local(strlit "child")) child _ Fn Name Roll)as(ret & last & Body & ->);exact Name. }
assert(Keep:forall p,frame_record p -> spendable a p=spendable u p).
{ intros p (Lo & Hi & _);change(w2n p+280<=2965299200)in Hi.
unfold spendable,cell_nat,gas_cell;rewrite !High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(failed_repayment_meter a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite (Keep parent Fr),(Keep child Fc)in H.
Qed.
End Qz2754.

Module Qz2755.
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

Import Qzdb Qz485 Qz2f5 Qz1 Qz352 Qz151 Qz2be Qz2bc Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz5 Qz47c Qz11f1 Qz2b7 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64).
Context (Gap:w2n prev+104<=w2n parent).
Context (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Lemma meter_copy(s t:S):
frame_record parent ->mapped s ->(w2n parent)+32<dimword 64 ->selected_output_range s scratchStart (w2n prev) ->
evaluate(cleanup_copy,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart (w2n prev)(proj1 M) ltac:(lia) Range Run)as K.
apply(KeepGood s t);[|exact Gi].
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
intros i I;unfold gas_cell;apply K;right;destruct I as[<-|[<-|[<-|[]]]];
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma meter_release(s t:S) r:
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
apply(KeepGood s t);[|exact Gi].
intros i I;unfold gas_cell;apply HK;destruct I as[<-|[<-|[<-|[]]]];rewrite Off by lia;lia.
Qed.
Lemma meter_before_release root(start s t:S) kind r:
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
+ exact(meter_copy u t Fr
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.

Theorem meter_message_dispatch root(start s t:S) kind r:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record parent ->active_child s parent ->(w2n parent)+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart (w2n prev))) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>meter_before_release root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(meter_release u t _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.

End Dispatch.
End Qz2755.

Module Qz2756.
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

Import Qz2755 Qzdb Qzd9 Qz2f5 Qz1 Qz488 Qz352 Qz151 Qz2be Qze5 Qzd8a Qz47d Qz17 Qz47f Qz50 Qz5 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):state_frame t=state_frame s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory t=memory s). Qed.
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

Theorem meter_failed_creation (s t:S) child empty r:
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
exact(meter_release parent prev Gap Good KeepGood u t _ Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qz2756.

Module Qz2757.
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
Import Qz48b Qz46d Qz48d Qz47e Qz46e.
Import Qz48e.
Lemma panop_fee_argument {F} state_fee op args (s t:state 64 F) r:
evaluate(unary_statement(gas_fee_name state_fee)(Panop op args),s)=(r,t) ->
(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists amount,eval s(Panop op args)=Some(ValWord amount).
Proof.
intros E Good;set(arg:=Panop op args:exp 64).
assert(A:exists v,eval s arg=Some v).
{ unfold unary_statement in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;fold arg in E.
destruct(eval s arg) as[v|] eqn:R;[eauto|injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad]. }
destruct A as(v & R);assert(Word:exists w,v=ValWord w).
{ unfold arg in R;cbn [eval] in R;destruct(extra.OPT_MMAP _ _) in R;[|discriminate R];destruct(EVERY _ _) in R;[|discriminate R].
destruct(pan_op _ _) in R;[injection R as <-;eauto|discriminate R]. }
destruct Word as[w ->];exists w;exact R.
Qed.
Theorem product_fee_chain {F}(s t:state 64 F) fee op args ev rec tail r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(unary_statement(gas_fee_name fee)(Panop op args),s)=(r,t) ->(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch G Run End;destruct(panop_fee_argument fee op args s t r Run End) as(amount & A).
destruct(gas_fee_call_chain s t fee _ amount ev rec tail r M Ch G A Run End) as(C & W);split;[exact C|lia].
Qed.
End Qz2757.

Module Qz2758.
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
Import Qz2a5 Qz489 ProtectedGlobal Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz2e3 Qz2c2.
Import Qz48b Qz46d Qz48d Qz47e Qz46e.
Import Qz2757 Qz48e Qz1a6e Qz9b0 Qz1a6d Qz481 Qz4e4 Qz51 Qz52 Qz50.
Definition exceptional_meter {F} ev rec tail (p:prog 64):=forall (s t:state 64 F) x,
mapped s ->current_chain s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")x),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Lemma equal_frame_meter {F}(s t:state 64 F)ev rec tail:memory_globals t=memory_globals s ->current_chain s ev rec tail ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof. intros Same Ch;destruct(same_memory_chain s t ev rec tail Same Ch);split;auto;lia. Qed.
Lemma meter_decl_exception {F} ev rec tail k sh e q:@exceptional_meter F ev rec tail q ->@exceptional_meter F ev rec tail(Dec k sh e q).
Proof.
intros H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_)) as[r u] eqn:B in E;injection E as -> <-.
destruct(same_memory_chain s (set_var k v s) ev rec tail eq_refl Ch) as(Ce & W).
destruct(H (set_var k v s) u x M Ce B) as(Cu & Less).
lazymatch goal with |-current_chain ?last _ _ _ /\_=>destruct(same_memory_chain u last ev rec tail eq_refl Cu) as(Ct & Wt) end;split;[exact Ct|lia].
Qed.
Lemma meter_readonly_prefix {F} ev rec tail p q:read_only no_reads p=true ->@exceptional_meter F ev rec tail q ->@exceptional_meter F ev rec tail(Seq p q).
Proof.
intros Check H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:P.
- injection E as -> ->;exact(equal_frame_meter s t ev rec tail (read_only_sound _ no_reads_sound p Check _ _ _ (proj1 M) P) Ch).
- destruct(same_memory_chain s u ev rec tail (read_only_sound _ no_reads_sound p Check _ _ _ (proj1 M) P) Ch) as(Cu & Wu).
destruct(H _ _ _ (mapped_preserved _ _ _ _ P M) Cu E) as(Ct & Less);split;[exact Ct|lia].
Qed.
Lemma meter_readonly_binding {F} ev rec tail name key sh args q:
@preserves_call F name ->@exceptional_meter F ev rec tail q ->@exceptional_meter F ev rec tail(DecCall key sh name args q).
Proof.
intros Pure H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite(proj1 M) in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[o|]z] eqn:B;[destruct o as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as[r u] eqn:Q in E;injection E as -> <-.
lazymatch type of Q with evaluate(_,?st)=_=>destruct(same_memory_chain s st ev rec tail (Pure _ _ _ _ L (set_locals ls(dec_clock s)) _ _ (proj1 M) B) Ch) as(Ce & We);
destruct(H st u x (mapped_preserved _ _ _ _ B M) Ce Q) as(Cu & Less) end.
lazymatch goal with |-current_chain ?last _ _ _ /\_=>destruct(same_memory_chain u last ev rec tail eq_refl Cu) as(Ct & Wt) end;split;[exact Ct|lia].
- injection E as -> -> <-;eapply equal_frame_meter;[|exact Ch];exact(Pure _ _ _ _ L (set_locals ls(dec_clock s)) _ _ (proj1 M) B).
Qed.
Lemma meter_fee_prefix {F} ev rec tail fee op args q:separated_records ev rec tail ->@exceptional_meter F ev rec tail q ->
@exceptional_meter F ev rec tail(Seq(unary_statement(gas_fee_name fee)(Panop op args))q).
Proof.
intros Geo H s t x M Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(unary_statement(gas_fee_name fee)(Panop op args),s)) as[[r|]u] eqn:P.
- injection E as -> ->;exact(product_fee_chain s t fee op args ev rec tail _ M Ch Geo P (or_intror(ex_intro _ x eq_refl))).
- destruct(product_fee_chain s u fee op args ev rec tail _ M Ch Geo P (or_introl eq_refl)) as(Cu & Wu).
destruct(H _ _ _ (mapped_preserved _ _ _ _ P M) Cu E) as(Ct & Less);split;[exact Ct|lia].
Qed.
Theorem create_finish_raised_meter {F} ev rec tail:separated_records ev rec tail ->@exceptional_meter F ev rec tail(function_body guestFn_create_finish).
Proof.
intro Geo;apply meter_decl_exception,meter_decl_exception,meter_readonly_prefix;[reflexivity|].
apply meter_readonly_prefix;[reflexivity|].
apply meter_readonly_binding;[exact(arithmetic_read_env (strlit "words_of") eq_refl)|].
apply(meter_fee_prefix _ _ _ false);[exact Geo|].
apply(meter_fee_prefix _ _ _ true);[exact Geo|].
intros s t x M Ch E;exact(False_rect _ (creation_install_avoids_evm s t x (proj1 M) E)).
Qed.
End Qz2758.

Module Qz2759.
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
Import Qz2461 Qzdb Qz3 Qz2758 Qz2cb Qz2e3 Qz17 Qz2e4 Qz5 Qz2ce Qz2cd Qz2d4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma raised_credit {F}(en z:state 64 F) child rec tail err:
mapped en ->current_chain en child rec tail ->separated_records child rec tail ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
spendable z child<=spendable en child.
Proof.
intros M Ch Geo Run.
pose proof(proj2(create_finish_raised_meter child rec tail Geo en z err M Ch Run))as Bound.
destruct(caught_fee_frame en child z err M (proj1 Ch) Run)as(_ & _ & _ & Keep).
pose proof(proj1(placed_basic _ _ _ Geo))as Roof.
destruct Geo as(Fr & Gap & Old).
assert(Same:chain_weight z tail=chain_weight en tail).
{ apply(total_footprint en z tail _ Old).
intros a (Sep & _);apply Keep;intros i I;apply separated_live_slot;[exact Sep|exact Roof|cbn in I;lia]. }
assert(Bit:runnable_bit z child rec=runnable_bit en child rec).
{ unfold runnable_bit,cell_nat,gas_cell.
rewrite !Keep;[reflexivity| |].
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_address in Eq by lia;lia. }
change(spendable z child+1+runnable_bit z child rec+chain_weight z tail<=
spendable en child+1+runnable_bit en child rec+chain_weight en tail)in Bound.
lia.
Qed.
End Qz2759.

Module Qz275a.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2463 Qz47e Qzdb Qz3 Qz1 Qz2462 Qz1c0 Qz2d5 Qz486 Qze5 Qz4d Qz4c Qz7f Qzd8a Qz324 Qz17 Qz2e4 Qz5 Qz2cd Qz2d4 Qz2d8 Qz152 Qz8c.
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

Theorem refill_credit {F}(s t:state 64 F)child:
mapped s ->frame_record child ->active_child s child ->evaluate(deposit_refill,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 192)as[spill]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 192 spill Ev (scalar_frame_access en child 192 M Fr ltac:(lia) eq_refl)S)as D.
change(spendable z child<=spendable en child).
rewrite(measured_fields en child reg spill R S);exact(refill_no_gain en z child reg spill rv Ev G D Body).
Qed.

Theorem halt_credit {F}(s t:state 64 F)child err:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->evaluate(deposit_halt,s)=(None,t) ->
spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (Var Local(strlit "err")) err _ Fn Err Run)as(rv & z & Body & ->).
set(en:=unary_entry s(strlit "err")err)in *.
destruct(gas_cell en child 64)as[reg]eqn:R;destruct(gas_cell en child 184)as[spent]eqn:S.
pose proof(frame_slot_read en child 64 reg Ev (scalar_frame_access en child 64 M Fr ltac:(lia) eq_refl)R)as G.
pose proof(frame_slot_read en child 184 spent Ev (scalar_frame_access en child 184 M Fr ltac:(lia) eq_refl)S)as D.
change(spendable z child<=spendable en child).
destruct(halt_exception_slots en z child spent reg err rv Ev eq_refl D G Body) as(Zero & _).
pose proof(halt_keeps_spill en z child spent reg err rv Ev eq_refl D G Body) as Spill.
unfold spendable,cell_nat;change(memory z(child+n2w 64)%w) with (gas_cell z child 64) in Zero;rewrite Zero,Spill,R;cbn;lia.
Qed.

Theorem recovery_credit {F}(s t:state 64 F) child err empty:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(recovery_suffix,s)=(None,t) ->
spendable t child<=spendable s child.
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
pose proof(refill_credit s v child M Fr Ev Refill)as A1.
pose proof(halt_credit v w child err (mapped_preserved _ _ _ _ Refill M) Fr Ev' Errv Halt)as A2.
assert(Keep:spendable t child=spendable w child).
{ unfold spendable,cell_nat,gas_cell;rewrite !Y,!X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity. }
lia.
Qed.
End Qz275a.

Module Qz275b.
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
Import Qz2464 Qz21ea Qz1979 Qz1a55 Qz2759 Qz275a Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz2462 Qz48c Qz486 Qz46 Qze5 Qz2f1 Qz2e3 Qzd8a Qz324 Qzd57 Qz17 Qz2e4 Qz50 Qz51 Qz5 Qz2cd Qz2d4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem caught_deposit_credit(s en z h last t:state 64 F) child err empty rec tail:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
current_chain s child rec tail ->separated_records child rec tail ->
spendable t child<=spendable s child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Chain Geo.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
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
pose proof(recovery_credit u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
assert(U:spendable u child=spendable h child).
{ unfold spendable,cell_nat,gas_cell;destruct Fr as(L & Roof & _).
change(w2n child+280<=2965299200)in Roof.
pose proof(proj1 High)as Hhi;change(forall a,scratchStart<=w2n a ->memory u a=memory h a)in Hhi;rewrite !Hhi by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Pre;exact M).
assert(Eq:memory_globals en=memory_globals s)by(change(memory_globals(state_frame en)=memory_globals(state_frame s));now rewrite Pre).
pose proof(proj1(same_memory_chain s en child rec tail Eq Chain))as Ce.
pose proof(raised_credit en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(state_frame t)child<=spendable(state_frame s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(state_frame h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.
End Handler.
End Qz275b.

Module Qz275c.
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
Import Qz275b Qz21eb Qz2466 Qz2467 Qz1979 Qz1a55 Qzd62 Qzdb Qz1 Qz44f Qz34d Qz46 Qze5 Qz2e3 Qzd8a Qzd57 Qz17 Qz2e4 Qz7e Qz5 Qz2cd Qz2d4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem deposit_credit (s en mid:state 64 F)child message empty rec tail:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
current_chain en child rec tail ->separated_records child rec tail ->
returned_deposit s en mid child message \/ spendable mid child<=spendable en child.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Chain Geo.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(creation_failed_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)
as((Gm & Pres) & (High & Keys & _) & Replay & Records & Pass).
pose proof High as Hhi.
change(forall a,scratchStart<=w2n a ->memory mid a=memory en a)in Hhi.
destruct Fr as(L & Roof & _);change(w2n child+280<=2965299200)in Roof.
unfold spendable,cell_nat,gas_cell;rewrite !Hhi by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_credit head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en d done h last mid child err empty rec tail Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Chain Geo).
Qed.
End Prefix.
End Qz275c.

Module Qz275d.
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
Import Qz21e4 Qz245f Qz2469 Qz275c Qz2467 Qz1979 Qz1a55 Qz245e Qz2014 Qz2465 Qz2468 Qz1a59 Qz1a6b Qz245d Qz245b Qz2304 Qzd62 Qzdb Qz1 Qz44f Qz34d Qz151 Qz46 Qz2f1 Qz2e3 Qzd8a Qzd57 Qz17 Qz47a Qz2e4 Qz7e Qz50 Qz51 Qz843 Qz5 Qz2d4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context (head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Definition metered_transition (s z:S) child rec parent prev message result:Prop:=
exists en mid,reached finish_body s creation_finish_prefix en /\state_frame en=state_frame s /\
has_word en(strlit "kind")(n2w 2) /\has_word en(strlit "child")child /\has_word en(strlit "msg")message /\
evaluate(creation_finish_prefix,en)=(None,mid) /\Live en /\G en /\
(~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->
spendable mid child<=spendable s child /\G mid /\recovery_safe en mid child /\call_records en mid tx msg /\gas_cell mid child 160<>panSem.Word(n2w 0) /\
preserves_reservations en mid bs tx msg fence first /\replay_extension en mid bs tx msg /\
exists u last,reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\ has_word u(strlit "kind")(n2w 2) /\ has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first).

Theorem metered_switch (before s z:S) child rec parent prev message result rest:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(finish_body,s)=(Some result,z) ->
current_chain s child rec ((parent,prev)::rest) ->separated_records child rec ((parent,prev)::rest) ->
metered_transition s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord (J & ev & r & p & pr & k & m & (_ & _ & (empty & Empty) & _) & _) (_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link) Flow Run Chain Geo.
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
assert(Eq:memory_globals en=memory_globals s)by(change(memory_globals(state_frame en)=memory_globals(state_frame s));now rewrite Frame).
pose proof(proj1(same_memory_chain s en child rec _ Eq Chain))as Ce.
split.
{ destruct(deposit_credit head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en mid child message empty rec _ (proj1 M) Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre Ce Geo)
as[Normal|Pay].
- exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))).
- change(spendable mid child<=spendable(state_frame s)child);rewrite <-Frame;exact Pay. }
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
End Qz275d.

Module Qz275e.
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
Import Qz24f5 Qz2469 Qz2754 Qz2756 Qz275d Qz245e Qz2014 Qz2468 Qz1a6b Qz245d Qz246c Qz24f2 Qz2304 Qzd62 Qzdb Qz46 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz1208 Qz47a Qzef9 Qz50 Qzf0b Qz5 Qz2cd Qz2d4 Qz1197.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem failed_creation_meter (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\ spendable z parent<=spendable s parent+spendable s child.
Proof.
intros M0 B0 E0 R0 F0 T0 N0;split.
{ refine(proj1(failed_creation_saved before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M0 B0 E0 R0 F0 _ N0)).
destruct T0 as(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed).
exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(fun H=>proj2(Failed H)))))))))). }
revert M0 B0 E0 R0 F0 T0 N0.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc (or_introl eq_refl) B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_links s mid child child Safe Fc (or_introl eq_refl) msg Cells Links). }
pose proof(recovery_links s mid child parent Safe Fr (or_intror Above) msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }
set(Credit:=fun y:S=>gas_cell y parent 32=gas_cell s parent 32 /\spendable y parent<=spendable s parent+spendable s child).
change(Credit(state_frame z));rewrite <-End;change(Credit last).
refine(meter_failed_creation parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
destruct(failed_arm_meter mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above)as(_ & Len & Pay).
unfold Credit;split.
- rewrite Len;unfold gas_cell;rewrite MemX;apply Slot;lia.
- assert(P:spendable x parent=spendable s parent).
{ unfold spendable,cell_nat;rewrite <-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold gas_cell;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,cell_nat,gas_cell;now rewrite MemX).
lia.
Qed.
End Qz275e.

Module Qz275f.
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
Import Qz18a Qz1f4e Qz1af6 Qzdb Qz3 Qz1afe Qz1af9 Qz1 Qz1ab6 Qz1ac6 Qz1afa Qz2bc Qz46 Qze5 Qz1b09 Qzd8a Qz11f8 Qz11fc Qz17 Qz1aff Qz1ae6 Qz1adc Qz1b00 Qz2ff Qz1b03 Qz10 Qz1af8 Qz2e4 Qz1adf Qz7e Qz843 Qz1c2c Qz1b90 Qz1a3 Qz5 Qz47c Qz203c Qzc Qz2cd Qz2d4 Qz479 Qz162 Qz1c8 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* Refund stores may touch both balance words. Only the suffix starting
   after repayment must preserve them while merging logs and deletions. *)
Definition paid_slots (parent a:word 64):Prop:=
a=(parent+n2w 88)%w \/a=(parent+n2w 64)%w \/a=(parent+n2w 192)%w.
Theorem paid_scratch_merge {F}(s t:state 64 F) parent child hp:
let P:=paid_slots parent in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(parent+n2w 88)%w ->(forall a,P a ->a<>(parent+n2w 96)%w) ->
owned_merge_log s parent P ->repayment_union_sites s P ->
evaluate(incorporate_success_call,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros P M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(success_call_entered incorporate_success_call s s t child None (proj1 M) Ch (reached_root _ _) Run (or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof Ev as Evc;change(active_child en parent)in Evc.
assert(Ch0:has_word en(strlit "child")child)by reflexivity.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(success_merge_cut en z parent child rv (proj1 Me) Evc Ch0 Sep)as(u & last & Cut & Back & Cu & Credit & At & Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(repayment_keeps_owned_log en u parent P Fr Prefix Own)as Owned.
pose proof(owned_log_repayment_scratch s u last parent hp rv P M Fr Ev Hp Hi Band Pub Away Union (reached_trans _ _ _ _ _ _ Visit At) Owned Cut)as Keep.
assert(Same:spendable z parent=spendable u parent).
{ unfold spendable,cell_nat,gas_cell;rewrite Back,(Keep _ (or_intror(or_introl eq_refl))),(Keep _ (or_intror(or_intror eq_refl)));reflexivity. }
change(spendable z parent<=spendable en parent+spendable en child);rewrite Same;exact Credit.
Qed.

Theorem successful_repayment_meter {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
spendable t parent<=spendable u parent+spendable u child.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(P:=paid_slots parent).
assert(Where:forall a,P a ->w2n parent<=w2n a /\w2n a<>w2n parent+96).
{ intros a [->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->a<>(parent+n2w 96)%w).
{ intros a A Eq;specialize(Where a A);subst a;rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab & kk & nn & oo & cc & sz & st & Htab & Ready & Order0 & OwnLog & Bound & Later & Clear).
pose proof Order0 as(_ & O0 & N0 & K0 & Tb).
assert(Log:owned_merge_log u parent P).
{ destruct OwnLog as(l & data & count & cap & Slot & Vec & Ll & Top & Pos & Fit & Span & Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A [(j & J & ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:repayment_union_sites u P).
{ pose proof(pair_owned u parent previous(full_pair u parent previous Pk))as Own0.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
assert(D0:Qz1afe.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(owned_sites_from_loop u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(refund_obligation2 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A.
exact(pop_reserved_clear u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(deletion_destination u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(union_entry_floor u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab kk nn oo cc sz st).
{ refine(bounded_deletion_frame u en tab kk nn oo cc sz st Ready(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;lia]. }
exact(paid_scratch_merge u t parent child hp Mu Fr Above (proj1(proj1 I)) Ch Ptr Limit
(fun a A=>or_intror(High a A)) (or_introl eq_refl) Away Log Union Run).
Qed.
End Qz275f.

Module Qz2760.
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
Import Qz1a55 Qz275f Qz2753 Qz245d Qz246c Qz24f2 Qz24f9 Qz1f4d Qz1f4e Qzd62 Qzdb Qz485 Qz1 Qz120d Qz2be Qz2bc Qze5 Qz1b09 Qz11f8 Qz17 Qz487 Qz1af8 Qz1b90 Qz5 Qz2d4 Qz1ad9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returned_arm_meter (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->gas_cell u parent 216=Word(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(returned_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
saved_exit u v parent previous bs tx msg fence first /\
gas_cell v parent 32=gas_cell u parent 32 /\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
split.
{ exact(returned_arm_saved head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok). }
unfold returned_message_arm in Arm.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
destruct(result_meter bs pl rows n bo arr tx log builder msg fence first c v cleanup_result parent previous o
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Low Gap Bc Ic ZeroC Tail Ok)as(Len & Pay).
rewrite Len,Pay;split;[apply Fields;unfold success_parent_fields;cbn;tauto|].
exact(successful_repayment_meter u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ).
Qed.
End Qz2760.

Module Qz2761.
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
Import Qz2754 Qz2755 Qz1a55 Qz245e Qz1a59 Qz2760 Qz245d Qz24f6 Qz245b Qz246c Qz24f3 Qz24f2 Qz246a Qz2304 Qz1f4e Qz13e7 Qzd62 Qzdb Qz34d Qz1b09 Qzd8a Qz113c Qz11f8 Qz17 Qz1208 Qz2053 Qz47a Qz487 Qz47f Qz1af8 Qz7e Qz50 Qz13e8 Qz1b90 Qz5 Qz11f1 Qze5f Qz2cd Qz2d4 Qz1197.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem message_finish_meter (head before s t:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent previous kind message rest result:
return_parent before s child rec parent previous kind message rest ->
kind<>n2w 2 ->return_bank s parent previous ->mapped s ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_body,s)=(Some result,t) ->
saved_exit s t parent previous bs tx msg fence first /\
gas_cell t parent 32=gas_cell s parent 32 /\ spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Pl Bo Gs Ready Flow Run.
pose proof Head as(C & L & _ & _ & _ & _ & Ahead & _ & _ & A & R & EnLink).
set(builder:=BuilderKeyBuffer buf)in *.
set(G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint & e & r & p0 & prev & k & m & Stack & Link &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog).
pose proof Stack as(Ev0 & Cur0 & _);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & P16 & P40).
pose proof EnLink as(L0 & L8 & L16 & L40).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
rewrite L16 in P16;injection P16 as <-;rewrite L40 in P40;injection P40 as <-.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) EnLink Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:return_bank u parent previous).
{ apply(return_bank_frame s u parent previous);[intros;unfold gas_cell;now rewrite Mem|exact Bank]. }
assert(Initial:saved_exit s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(preserve_reservations_trans s (switch_parent s parent previous) u _ _ _ _ _
(proj1(switch_keeps_reservations s parent previous bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ Frame)).
- intros;unfold gas_cell;now rewrite Mem.
- intros;unfold gas_cell;now rewrite Mem. }

set(Credit:=fun z:S=>gas_cell z parent 32=gas_cell s parent 32 /\ spendable z parent<=spendable s parent+spendable s child).
assert(Arms:forall p v o,(p=failed_message_arm \/p=returned_message_arm) -> reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
(saved_exit s v parent previous bs tx msg fence first /\ Credit v) /\(o=None ->selected_output_range v scratchStart(w2n previous))).
{ intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(saved_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
assert(H:saved_exit u v parent previous bs tx msg fence first /\ gas_cell v parent 32=gas_cell u parent 32 /\
spendable v parent<=spendable u parent+spendable u child).
{ destruct Which as[->| ->].
- exact(failed_arm_meter s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok Above).
- exact(returned_arm_meter head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Ok).
}
destruct H as(Out & Len & Pay);split;[exact(saved_exit_trans s u v _ _ _ _ _ _ _ Initial Out)|].
unfold Credit;unfold spendable,cell_nat,gas_cell in Len,Pay |- *;rewrite Mem in Len,Pay;auto. }
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- refine(saved_exit_frame s last t _ _ _ _ _ _ _ (eq_sym End) _).
refine(saved_message_dispatch s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
intros p v o W J E F;destruct(Arms p v o W J E F)as((H & _) & D);auto.
- change(Credit(state_frame t));rewrite <-End.
change(Credit last).
refine(meter_message_dispatch parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
+ intros x y Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto.
+ intros p v o W J E F;destruct(Arms p v o W J E F)as((_ & H) & D);auto.
Qed.
End Qz2761.

Module Qz2762.
Import asm.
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
Import Qz2329 Qz1a55 Qz275f Qz2753 Qz246c Qz24f2 Qz1f4d Qz1f4e Qzd62 Qzdb Qz485 Qz1 Qz120d Qz488 Qz2bc Qz46 Qze5 Qz1b09 Qzd8a Qz11f8 Qz17 Qz1af8 Qzef9 Qz1b90 Qz5 Qz2cd Qz2d4 Qz1ad9 Qz2328.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_result_slots (s t:S) ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall i,List.In i [32;64;192] ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr (Act & Cur & (empty & Emp) & Stack) Low Gap Bank Run Flow.
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros i I;unfold gas_cell;rewrite(f_equal (@memory _ _)End:memory t=memory z).
fold (gas_cell z ev i);rewrite(discard_push_meter_slots x z [Var Local(strlit "av")] ev rec r Mx Fr Sx Gap Bk Push Flow i ltac:(cbn in I;lia)).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
Theorem normal_arm_credit (head u v:state 64 HostMemory.HostMemory) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
gas_cell v parent 32=gas_cell u parent 32 /\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(creation_result_slots c v parent previous o (mapped_preserved _ _ _ _ Succ Mu)
Fr (proj1 Ic) Low Gap Bc Tail Ok)as Slots.
split;[rewrite Slots by(cbn;tauto);apply Fields;unfold success_parent_fields;cbn;tauto|].
pose proof(successful_repayment_meter u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
unfold spendable,cell_nat in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End Qz2762.

Module Qz2763.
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

Import Qz2755 Qzdb Qzd9 Qz2f5 Qz1 Qz488 Qz352 Qz151 Qz2be Qze5 Qzd8a Qz47d Qz17 Qz50 Qz5 Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context (KeepGood:forall s t, (forall i,List.In i [32;64;192] ->gas_cell t parent i=gas_cell s parent i) -> Good s -> Good t).
Local Lemma good_frame(s t:S):state_frame t=state_frame s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold gas_cell;now rewrite(f_equal (@memory _ _)Eq:memory t=memory s). Qed.
Lemma normal_creation_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->Good u) ->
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
change(gas_cell s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as <-.
assert(T:eval x test=Some(ValWord(n2w 0))) by(unfold test;cbn [eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(successful_create_result,x)=(r,v)) in Choice.
assert(Ex:has_word x(strlit "empty")empty)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with (s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.

Theorem meter_normal_creation (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag
(fun x z E C Emp R=>Arms x z o E C Emp R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(meter_release parent prev Gap Good KeepGood u t _ Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qz2763.

Module Qz2764.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4e4 Qz2461 Qz1bdb Qz47e Qzdb Qz3 Qz1 Qz9b0 Qz2022 Qze5 Qz48e Qzdf8 Qzd8a Qz324 Qz17 Qz2ff Qz1a6d Qz2757 Qz7e Qz82e Qz51 Qz48a Qz5 Qz2cd Qz2d4 Qz8c.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import extra.
Local Opaque evaluate guest_table.
Lemma product_fee_credit {F} fee op args (s t:state 64 F) ev:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(unary_statement(gas_fee_name fee)(Panop op args),s)=(None,t) ->
spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
destruct(panop_fee_argument fee op args s t None Run (or_introl eq_refl))as(amount & A).
pose proof(gas_fee_lookup fee)as Fn;rewrite <-(proj1 M)in Fn.
destruct(unary_return s t _ _ _ _ _ Fn A Run)as(ret & z & Call & ->).
set(en:=unary_entry s(strlit "amount")amount)in *.
change(spendable z ev<=spendable en ev).
assert(Amt:has_word en(strlit "amount")amount)by reflexivity.
destruct fee.
- destruct(gas_cell en ev 64)as[reg]eqn:R;destruct(gas_cell en ev 72)as[bank]eqn:B;destruct(gas_cell en ev 192)as[spill]eqn:S.
exact(saturated_charge_credit en z ev reg bank spill amount ret (proj1 M) Ev Amt
(frame_gas_slot_access en ev M Fr)(conj R(conj B S)) Call).
- pose proof(charge_spendable en z ev amount ret M Fr Ev Amt Call);lia.
Qed.
Theorem normal_install_credit {F}(s t:state 64 F) child message ret:
frame_record child ->mapped s ->active_child s child ->has_word s(strlit "child")child ->has_word s(strlit "msg")message ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists n c last,reached body s creation_install_tail c /\has_word c(strlit "n")n /\w2n n<=65536 /\
gas_cell s child 128=panSem.Word n /\has_word c(strlit "msg")message /\active_child c child /\
spendable c child<=spendable s child /\child_fee_frame s c child /\evaluate(creation_install_tail,c)=(Some(panSem.Return ret),last) /\
memory_globals last=memory_globals t.
Proof.
intros Fr M A Kid Msg Run.
destruct(returned_deposit_message s t child ret Kid Run)as(n & x & u & Length & Message & Size & Nx & Cx & Dx & Same & End & Site & Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:child_fee_frame s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0099.Qz2461.Move s child s x M Same Dx (Qzdf8.reached_byte_order _ _ _ _ Site) Ps)as Px.
unfold create_deposit_tail in Tail;cbn [function_body guestFn_create_finish panLang.body] in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & p & ls & rt & val & z & last & Args & Look & _ & Words & At & Fees & ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(arithmetic_read_env (strlit "words_of")eq_refl _ _ _ _ Look (set_locals ls(dec_clock x)) z _ (proj1 Mx) Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D & _ & B & _).
assert(Pa:child_fee_frame s a child)by(exact(ProofBatch0099.Qz2461.Move s child x a Mx Read D B Px)).
assert(Aa:active_child a child)by(unfold active_child;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:has_word a(strlit "n")n)by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest a _ _ (frame_statement_exit q eq_refl) Fees)as(b & Reg & Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest b _ _ (frame_statement_exit q eq_refl) Fees')as(c & Bank & Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0099.Qz2461.fee_fields s child q eq_refl a None b Ma (conj Pa Aa) Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0099.Qz2461.fee_fields s child q eq_refl b None c (mapped_preserved _ _ _ _ Reg Ma) Pb Bank I)as Pc end.
assert(Visit:reached body s creation_install_tail c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:has_word c(strlit "n")n).
{ unfold has_word;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(frame_slot_sound (strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
pose proof(product_fee_credit false _ _ a b child Ma Fr Aa Reg)as Pay1.
pose proof(product_fee_credit true _ _ b c child (mapped_preserved _ _ _ _ Reg Ma) Fr (proj2 Pb) Bank)as Pay2.
assert(Eq:spendable a child=spendable s child).
{ change(spendable z child=spendable s child);unfold spendable,cell_nat,gas_cell.
rewrite(f_equal fst Read:memory z=memory x),(f_equal fst Same:memory x=memory s);reflexivity. }
assert(Pay:spendable c child<=spendable s child)by lia.
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj (proj2 Pc)(conj Pay(conj(proj1 Pc)(conj Install End))))))))).
unfold has_word;rewrite McSlot;exact Msg.
Qed.
End Qz2764.

Module Qz2765.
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
Import Qz21e4 Qz2461 Qz2467 Qz2764 Qz2503 Qz2505 Qz1979 Qz1a55 Qz2465 Qz1a59 Qz1a6b Qz2507 Qzd62 Qzdb Qz3 Qz1 Qz34d Qz46 Qze5 Qzdf8 Qzd8a Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz2cd Qz2d4 Qz162 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Opaque evaluate guest_table guestAst.

(* Retain the reached setter rather than assuming a particular location
   for the nested message. *)
Theorem returned_setter_credit {F}(s en mid:state 64 F) child message hp:
frame_record child ->mapped en ->active_child en child ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
returned_deposit s en mid child message ->
exists c x y rv n key,
reached finish_body s (function_body guestFn_set_code)x /\
spendable x child<=spendable en child /\mapped c /\mapped x /\child_fee_frame en c child /\
gas_cell en child 128=panSem.Word n /\w2n n<=65536 /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")n /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\
w2n hp+w2n n<=w2n heap_limit /\
table_heap_frame c x hp (heap_next hp (n+n2w 8)%w) /\
globals x=globals c |+ (strlit "heap_ptr",ValWord(heap_next hp (n+n2w 8)%w)) /\
(forall a,scratchStart<=w2n a ->memory x a=memory c a) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros Fr M A H Cap (_ & d & done & ret & At & Ch & Ms & Pre & Run & End).
assert(Md:mapped d)by(change(mapped(state_frame d));rewrite Pre;exact M).
assert(Ad:active_child d child)by(change(active_child(state_frame d)child);rewrite Pre;exact A).
destruct(normal_install_credit d done child message ret Fr Md Ad Ch Ms Run)
as(n & c & last & Visit & Narg & Small & Size & Msg & Active & Pay & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:child_fee_frame en c child)by(change(child_fee_frame(state_frame d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 C);exact H).
destruct(install_target c last hp n ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Heap & Globals & Body & Close & (m & key & LocalMsg & Addr & Cell) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
assert(Deb:spendable x child<=spendable en child).
{ change(spendable c child<=spendable(state_frame d)child)in Pay;rewrite Pre in Pay.
assert(Same:spendable x child=spendable c child).
{ destruct Fr as(Lo & Roof & _);change(w2n child+280<=2965299200)in Roof.
unfold spendable,cell_nat,gas_cell;rewrite !High by(change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
now rewrite Same. }
split;[exact(reached_trans _ _ _ _ _ _ At Enter)|split;[exact Deb|]].
refine((conj Mc(conj(path_mapped _ _ _ _ Md Enter)
(conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(gas_cell(state_frame d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
rewrite(f_equal (@memory_globals _)End:memory_globals mid=memory_globals done),<-Back,
(f_equal (@memory_globals _)Close:memory_globals last=memory_globals y).
split;[reflexivity|split].
+ rewrite(f_equal (@memaddrs _ _)End:memaddrs mid=memaddrs done),D,
<-(f_equal (@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+ rewrite(f_equal (@be _ _)End:be mid=be done),B,
<-(f_equal (@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem deposit_heap_credit (s en mid:state 64 F) child message:
mapped en ->active_child en child ->frame_record child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s (function_body guestFn_set_code)x /\
spendable x child<=spendable en child /\table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) /\mapped x /\G x /\Live x /\active_child x child /\
heap_ptr_at x (heap_next hp (len+n2w 8)%w) /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n heap_limit /\
preserves_reservations en x bs tx msg fence first /\call_records en x tx msg /\replay_extension en x bs tx msg /\
recovery_safe en x child /\gas_cell x child 160=panSem.Word(n2w 0) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
memory_globals mid=memory_globals y /\memaddrs mid=memaddrs y /\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(returned_setter_credit s en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Pay & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(setter_heap head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step (eq_trans Gl (f_equal (fun g=>g |+ (strlit "heap_ptr",ValWord(heap_next hp (len+n2w 8)%w))) (proj1 Fee))))as(Gx & Lx).
destruct(install_resources en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P & C & R).
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Pay|split;[exact Step|]]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End Qz2765.

Module Qz2766.
Import Qz9e3 Qz891.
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
Import Qz2509 Qz22b1 Qz2765 Qz2467 Qz1979 Qz1a55 Qz242d Qz2468 Qz24ff Qz252a Qz2508 Qz252b Qzdb Qz3 Qz34d Qz436 Qz46 Qze5 Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz2cd Qz2d4 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem deposit_completed_credit input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
spendable mid child<=spendable en child.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_heap_credit head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Pay & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
assert(Sep:readable_key bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:gas_cell x message 32=gas_cell en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold gas_cell;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(created_key_keep en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(setter_sponge start x y rv Map Base (reached_trans _ _ _ _ _ _ Sys Hit) Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:setter_child x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(recovery_stack en x child child Safe Fr(or_introl eq_refl) Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl) Buf).
- split;[exact(recovery_links en x child child Safe Fr(or_introl eq_refl) msg Cells Links)|exact Rx]. }
pose proof(setter_complete input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(Effect & Wxy).
pose proof Effect as(Gy & Ly & _).
pose proof(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia)
y mid (mapped_preserved _ _ _ _ Body Mx) Gy Ly Back Dom Byte)as End.
destruct(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)
as(Gm & Lm & Prot & Pr & Ca & Rep).
pose proof(setter_child_frame x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W & K & Dt & Grow).
assert(Same:spendable mid child=spendable x child).
{ unfold spendable,cell_nat,gas_cell.
destruct Fr as(_ & Roof & _);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite !W by(rewrite frame_slot_offset by lia;lia);reflexivity. }
now rewrite Same.
Qed.
End Qz2766.

Module Qz2767.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz1219 Qz21e4 Qz2469 Qz252d Qz2766 Qz2467 Qz2463 Qz1979 Qz1a55 Qz245e Qz2014 Qz242d Qz2468 Qz1a59 Qz1a6b Qz245d Qz245b Qz2304 Qz24ff Qz244a Qz244b Qzd62 Qzdb Qz3 Qz1 Qz44f Qz34d Qz151 Qz436 Qz46 Qzd8a Qzd57 Qz17 Qz47a Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz40a Qz843 Qz1a3 Qz5 Qz1d Qz2d4 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
exists mid u last,spendable mid child<=spendable s child /\(exists sn,reached finish_body s creation_finish_prefix sn /\state_frame sn=state_frame s /\
has_word sn(strlit "kind")(n2w 2) /\has_word sn(strlit "child")child /\has_word sn(strlit "msg")message /\
evaluate(creation_finish_prefix,sn)=(None,mid) /\returned_deposit s sn mid child message) /\
setter_words s mid bs tx msg fence first /\
memaddrs mid=memaddrs s /\(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
mapped mid /\call_records s mid tx msg /\replay_extension s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\has_word u(strlit "kind")(n2w 2) /\has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
(en & mid & Site & Frame & Kind & Ch & Ms & Pre & Le & Ge & Ret & Next).
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal (@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
assert(Child:setter_child s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(setter_child_frame s en child rec bs tx msg Fc (setter_full s en(epilogue_frame s en Frame))
(replay_frame s en bs tx msg Frame) Child)as Ce.
assert(Loce:readable_target bs tx msg fence first en child)by exact(readable_target_frame bs tx msg fence first s en child Frame Loc).
pose proof(deposit_completed_credit input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)as Pay.
destruct(deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
exists mid,u,last.
split;[change(spendable mid child<=spendable(state_frame s)child);rewrite <-Frame;exact Pay|].
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(setter_words_trans s en mid bs tx msg fence first (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal (@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj (mapped_preserved _ _ _ _ Pre Me)
(conj (call_records_trans s en mid tx msg (call_records_frame s en tx msg Frame) Records)
(conj (replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2767.

Module Qz2768.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz1219 Qz2762 Qz24fc Qz2469 Qz1979 Qz2763 Qz252f Qz2767 Qz1a55 Qz245e Qz2014 Qz242d Qz2468 Qz1f4f Qz245d Qz246c Qz24f2 Qz2304 Qz13e7 Qzd62 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qz11f8 Qzd57 Qz17 Qz1208 Qz47a Qzdfe Qz60f Qz7e Qz50 Qz40a Qz13e8 Qzf0b Qz5 Qze5f Qz1d Qz2cd Qz2d4 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_finish_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
split.
{ exact(proj1(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow)). }
destruct(normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }
set(Credit:=fun y:state 64 HostMemory.HostMemory=>gas_cell y parent 32=gas_cell s parent 32 /\spendable y parent<=spendable s parent+spendable s child).
change(Credit(state_frame z));rewrite <-End;change(Credit last).
refine(meter_normal_creation parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,cell_nat;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
destruct(normal_arm_credit head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as(Len & Pay).
unfold Credit;split.
- rewrite Len;unfold gas_cell;rewrite MemX;apply Slot;lia.
- assert(EqParent:spendable x parent=spendable s parent).
{ unfold spendable,cell_nat;rewrite <-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold gas_cell;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,cell_nat,gas_cell;now rewrite MemX).
lia.
Qed.
End Qz2768.

Module Qz2769.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz2469 Qz1979 Qz2768 Qz1a55 Qz245e Qz242d Qz1a59 Qz1a6b Qz245d Qz246c Qz2304 Qz1f55 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz5 Qz1d Qz2d4 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_selection_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold active_child in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->gas_cell s child i=gas_cell before child i).
{ intros i Small;unfold gas_cell;apply High.
destruct Fr as(Lo & Hi & _);change(w2n heap_limit)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(LocS:readable_target bs tx msg fence first s child).
{ refine(readable_target_regions bs tx msg fence first before s child _ _ (WordKeep 112 ltac:(lia)) Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia. }
refine(normal_finish_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz2769.

Module Qz276a.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz2469 Qz2751 Qz275e Qz1979 Qz2761 Qz275d Qz2769 Qz1a55 Qz245e Qz242d Qz1a59 Qz1a6b Qz245d Qz246c Qz2304 Qz1f55 Qzdb Qz3 Qz34d Qz436 Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz5 Qz1d Qz2d4 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem selected_finish_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
(kind=n2w 2 ->readable_target bs tx msg fence first before child /\gas_cell before child 112=panSem.Word message) ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev kind message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(finish_body,s)=(Some result,z) ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
saved_exit s z parent prev bs tx msg fence first /\
gas_cell z parent 32=gas_cell s parent 32 /\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ exact(message_finish_meter head before s z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
child rec parent prev kind message rest result Return Other Room M Pl Bo Gs Parked Flow Run). }
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(normal_selection_meter input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_meter before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qz276a.

Module Qz276b.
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
Import Qz1b68 Qz2469 Qz1924 Qz1a7d Qz1979 Qz20b8 Qz2064 Qz2063 Qz2018 Qz1a55 Qz204f Qz245e Qz1a59 Qz1a6b Qz230d Qz246c Qz2304 Qz1a57 Qz1f55 Qzd62 Qzf0a Qzdb Qz44c Qz25f Qz46 Qz1c5 Qz31c Qzd57 Qz1ad0 Qz17 Qz2ff Qz7e Qz50 Qz96b Qzf0b Qz5 Qz2cd Qz96c Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64).

Theorem finish_credit_entry (start head pre x ep en:S) cell dir floor packet stop child0 rec0 p0 prev0 k0 msg0 tail:
mapped (dec_clock pre) ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
(forall rec p,parked_edge pre rec p ->parent_ready pre bs tx msg fence first p rec) ->
reached frame_iteration(dec_clock pre)frame_finish_select x ->state_frame x=state_frame pre ->
evaluate(epilogue_call,x)=(None,ep) ->state_frame en=state_frame ep ->
eval ep kind_test=Some(ValWord(n2w 0)) ->
return_parent pre en child0 rec0 p0 prev0 k0 msg0 tail ->
return_bank en p0 prev0 /\parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
preserves_reservations pre en bs tx msg fence first /\
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) en.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Old Site X Epi Same Test HeadParent.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop (dec_clock pre) x X Gp)as Gx.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(path_clock_bound _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi M)).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
pose proof HeadParent as(Chain & Link0 & _ & Fc & _ & _ & Above & Fp & Gap & Child & Cont & EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(child_has_parked_bank start pre child0 rec0 p0 prev0 tail
(proj1(proj1(proj1 Sep))) Chain)as Bk.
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
assert(Reservations0:preserves_reservations pre en bs tx msg fence first).
{ exact(preserve_reservations_trans _ x _ _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ X)
(preserve_reservations_trans x ep en _ _ _ _ _ Pres(preserve_reservations_frame _ _ _ _ _ _ _ Same))). }
split.
2:{ split;[exact Reservations0|exact(entry_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same)]. }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _ ((p0,prev0)::tail)
(conj Chain(or_introl eq_refl))))))as Ready.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:parked_return_fields bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal (@memory _ _)X:memory x=memory pre)as Mem.
rewrite(f_equal (@globals _ _)X:globals x=globals pre),Cur0 in Rc;injection Rc as <-.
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
End Pop.
End Qz276b.

Module Qz276c.
Import Qz9e3 Qz891.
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
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz25bd Qz274c Qz2313 Qz2532 Qz276a Qz276b Qz1979 Qz1a55 Qz2430 Qz1a6b Qz3 Qz436 Qz1c5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp (Sep & Bank & Joint) Ready
mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
refine(selected_finish_credit input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow).
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qz276c.

Module Qz276d.
Import Qzea5.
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

Import Qz2098 Qz274c Qz20b5 Qz273d Qz276c Qz2733 Qz1979 Qz21b3 Qz20fe Qz2097 Qz1a55 Qz2430 Qz1f55 Qzd62 Qz3 Qz437 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz60f Qz10 Qz1911 Qz7e Qz1a3 Qz5 Qz190e Qz1d Qzc Qz1830 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Definition writer_meter_cases cut:Prop:=
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)last_writer_bytes ->
aligned_at y base /\uncovered_debit x y credit).

Definition writer_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->writer_meter_cases prev) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem writer_funding_sound (Extra:S->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall x,Extra x ->G x /\readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)) ->
writer_funded_steps Extra lower ->cleanup_funded_steps start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Extra lower.
Proof.
intros D Equal main M Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble Order Fit Low Addr Pl Bo Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers & Rest);split;[|exact Rest].
intros prev Eq Bound;split;[|exact(Writers prev Eq Bound)].
intros x y j Pr On Run Again TimeY Meter Clean.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
pose proof(Earlier x Pr On Above)as Boundary.
destruct(Extract x (proj1(Heads x Pr On Above)))as(Gx & Read & (_ & Active) & _).
assert(L:Live x).
{ destruct Boundary as(_ & (ev & rec & tail & root & stack & ((E & _) & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
rewrite Equal in M,Sys,Unp,P,Nibble,Boundary.
exact(finish_credit_ready input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M (Qz437.declaration_base guestAst _ s0 D) Sys Iter Unp P Time PL Before After Output Array Floor Sponge Nibble (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) Order Fit Low Addr Pl Bo Gx L Boundary Read).
Qed.
End Cleanup.
End Qz276d.

Module Qz276e.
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

Import Qz1d6c Qz2098 Qz274c Qz20b5 Qz273d Qz274f Qz2750 Qz2733 Qz1a44 Qz1979 Qz21b4 Qz21b3 Qz20fe Qz2097 Qz1a55 Qz2430 Qz1f41 Qz21ae Qz276d Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qzd8a Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz10 Qz1911 Qz7e Qz1a3 Qz5 Qz190e Qz1d Qzc Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Definition launch_meter_cases cut:Prop:=
(forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->clock y=cut+1 ->
banked_buffer_head start x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
~early_dispatch_exit(dec_clock x)b ->~short_stack_at(dec_clock x)b ->List.In(w2n b)[240;241;242;244;245;250] ->
aligned_at y base /\uncovered_debit x y credit).

Definition launch_funded_steps (Extra:state 64 HostMemory.HostMemory->Prop) lower:Prop:=
forall cut,lower<=cut ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) cut ->past_meter head cut ->
cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(cut_heads start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->launch_meter_cases prev) /\
funded_packet_steps start head cut bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
funded_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first head cut).

Theorem launch_funding_sound (Extra:S->Prop) lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->storage_key_order bs tx ->
(forall x,Extra x ->G x /\readable_launcher bs tx msg fence first x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb) ->
launch_funded_steps Extra lower ->
writer_funded_steps start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers & Rest);split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(N.eq_dec(w2n b)255)as[Kind|Other].
2:{ refine(Writers prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS _).
unfold last_writer_bytes in Bytes;cbn[List.In]in Bytes|-*;intuition congruence. }
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as((((_ & X) & CR) & _) & _ & Joint).
destruct(Extract x (proj1(Heads x Pr On Above)))as(Gx & Read & Old & kb & Layout).
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
refine(destruct_meter_event start x y base credit j pc b M (reached_trans _ _ _ _ _ _ Sys Visit) On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) x eq_refl Joint)as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(E' & R' & _).
change(active_child x child)in E';change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r))in R'.
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Bal:bal_inv en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak en).
{ apply(bal_inv_frame en x en root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak Frame).
refine(conj Nest(conj(conj Xs(conj(CR ev rec tail Cs)_))(conj(conj(proj1(proj1 Xs))L)Ix))).
intros p _;now rewrite(f_equal (@memory 64 _)Frame:memory en=memory x). }
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x en Frame Old)as Good.
destruct(readable_same bs tx msg fence first x en Frame Read)as(Loc & Marks & _).
pose proof(proj1(proj1(proj1(proj1(proj1(proj2 Bal))))))as Act.
unfold w2w in Fe;rewrite Kind in Fe.
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
rewrite Equal in Sys,U,P.
exact(destruct_dispatch_meter input ctxt s0 k main sys en u start address (w2n packet+96) kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P Ms (reached_trans _ _ _ _ _ _ Iter Inside) Fe Bal (Loc ev Act) Order ltac:(lia) Time
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
(orders_memory msg tx x en (f_equal (@memory 64 _)Frame) (proj1(proj2 Gx))) Marks (proj1(proj1 Good) ev Act) Call).
Qed.
End Cleanup.
End Qz276e.

Module Qz276f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225a Qz3 Qz1569 Qz13d6 Qz13ce Qz436 Qz22 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz255 Qz1a3 Qz5 Qz1d2e Qz1d Qz1a2.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma lookup_high input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run (target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(executing_stack_floor x ev rec St)as Low.

intros a Bound.
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz276f.

Module Qz2770.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz248 Qz191 Qz2b6 Qz7e Qz50 Qz5.
Open Scope N_scope.

(* The same reflected path checker handles protected memory, active frame
   and spendable gas. Local bindings and clock ticks disappear on both sides. *)
Section Relation.
Context {F:Type} (rel:state 64 F->state 64 F->Prop).
Definition path_rel (s t:state 64 F):=rel(state_frame s)(state_frame t).
Hypothesis path_refl:forall s,path_rel s s.
Hypothesis path_trans:forall s u t,path_rel s u->path_rel u t->path_rel s t.
Definition rel_call_at root (start:state 64 F) f:=forall s args p ls rt t v,
entry_call s f args p ls rt -> reached root start p (set_locals ls (dec_clock s)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->path_rel s t.
Local Opaque evaluate guest_table.
Lemma straight_rel_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->rel_call_at root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->path_rel s t.
Proof.
induction p;cbn [straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;apply path_refl.
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s)) as [[r|] u] eqn:Run;[discriminate|].
eapply path_trans;[eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run]|
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E]].
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s e) as [[[w]| | ]|] eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run _ _ _ _ _ Guard)) as At.
destruct(negb _) eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as [[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate];destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:Look;[|discriminate].
destruct(clock s=?0) eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] u] eqn:Run;[destruct r|];try discriminate.
destruct(negb _) eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt) by (exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
eapply(env m H s l body ls rt u _ Enter);[eapply reached_child;[exact R|eapply called_run;exact Enter]|exact Run].
Qed.

Lemma prefix_rel_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->rel_call_at root start f) mark target u p s:
caller_path mark target u p s -> prefix_gas mark allow p=true ->reached root start (before_mark mark p) s ->path_rel s u.
Proof.
induction 1;intros Checked R;[apply path_refl| | |].
- cbn [before_mark] in R;cbn [prefix_gas] in Checked;rewrite H in Checked,R;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]].
- cbn [before_mark] in R;cbn [prefix_gas] in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as [A B].
eapply path_trans;[eapply straight_rel_sound;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0]|
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]]].
- cbn [before_mark] in R;cbn [prefix_gas] in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as [A B].
pose proof(env _ A _ _ _ _ _ _ _ H0 (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ H0)) H1) as Step.
assert(Rest:path_rel (set_var k v (set_locals(locals s) mid)) u) by
(eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]]).
exact(path_trans s mid u Step Rest).
Qed.

End Relation.
End Qz2770.

Module Qz2771.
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
Import Qz18a Qz95d Qz1 Qz253 Qz254 Qze5 Qz7f Qz180 Qz10 Qz7e Qz50 Qz5 Qz49 Qzc Qz96d Qz25a Qz8c.
Open Scope N_scope.
Theorem rejected_call_gas_site {F}(s t:state 64 F) ev empty flag gas:
has_word s(strlit "gas")gas ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\exists u last,has_word u(strlit "gas")gas /\reached begin_generic s reject_branch u /\
evaluate(reject_branch,u)=(Some(panSem.Return flag),last) /\state_frame t=state_frame last /\globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run Nonone.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit clear_at_call eq_refl) Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body) as(v & last & V & Tail & End2).
destruct(Qz180.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(launch_returns_one _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(depth_test_returns_zero _ _ _ Guard)|].
unfold depth_test in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u (fst(fst depth_parts)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Loc:locals y=locals x).
{ destruct(source_work_total statement_steps clear_at_call x)as(k & W).
destruct(discard_returned_grade x y _ _ k Clear W)as(vs & p & ls & sh & rv & post & j & Args & Lookup & Call & _ & -> & _).
reflexivity. }
exists u,last;split.
{ unfold has_word,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run (fst(fst depth_parts)) reject_branch panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qz2771.

Module Qz2772.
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
Import asm.
Import Qz18a Qzed7 Qz2a0 Qz2752 Qz2771 Qzdb Qz1 Qz253 Qz254 Qz1403 Qz13ce Qze5 Qz4d Qz7f Qzd8a Qz1c32 Qz1c35 Qz7 Qz1f24 Qz17 Qz47f Qz2ff Qz10 Qz1bda Qzef9 Qz7e Qz50 Qz5 Qzc Qz2cd Qz2d4 Qz96d Qz64.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma reject_push_credit {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(reject_push_tail,s)=(Some(panSem.Return rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run.
set(args:=[panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return rv),t))in Run.
destruct(returning_sequence(discard "stack_push" args) _ _ _ _ eq_refl Run)as(u & Push & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _ <-.
destruct(source_work_total statement_steps (discard "stack_push" args) s)as(k & W).
destruct(discard_returned_grade s _ _ _ k Push W)as(vs & p & ls & sh & value & z & j & Args & Lookup & Body & _ & -> & _).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
exact(push_spendable (set_locals ls(dec_clock s)) z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.

Lemma reject_branch_credit {F}(s t:state 64 F) ev rec rv gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->evaluate(reject_branch,s)=(Some(panSem.Return rv),t) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(reject_push_credit w t ev rec rv (mapped_preserved _ _ _ _ Cond Mv) Fr (proj1(proj1 Iw)) Push).
refine(N.le_trans _ _ _ (conditional_refund_meter v w ev Mv Fr (proj1(proj1(proj1 Iv))) Cond) _).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold has_word in Gas,Amt;rewrite Gas in Amt;injection Amt as <-.
unfold spendable,cell_nat,gas_cell in *.
rewrite Other,Other,(Keep (ev+n2w 192)%w) by(intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia).
rewrite Total,Reg;pose proof(word_add_no_gain reg gas);lia.
Qed.

Theorem rejected_generic_credit {F}(s t:state 64 F) ev rec flag gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Sx Gas Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(rejected_call_gas_site s t ev empty flag gas Gas (proj1 M)Ev Empty Run Reject)as(_ & u & last & Amount & At & Branch & End & Gl & Mem).
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
change(spendable(state_frame t)ev<=spendable s ev+w2n gas);rewrite End.
refine(N.le_trans _ _ _ (reject_branch_credit u last ev rec flag gas (path_mapped _ _ _ _ M At) Fr Gap (proj1 Iu) Amount Branch) _).
unfold spendable,cell_nat;rewrite !Keep by auto;lia.
Qed.
End Qz2772.

Module Qz2773.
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
Import asm.
Import Qzed7 Qz2a0 Qz2737 Qz1d7b Qz2772 Qz1be5 Qzdff Qz47e Qzdb Qz3 Qz1 Qz253 Qz254 Qz13d2 Qz1403 Qz13ce Qzfad Qzd91 Qze5 Qz4d Qz7f Qzd8a Qz1c39 Qz1c32 Qz1c35 Qz45f Qz1f24 Qz17 Qz1bdc Qzed6 Qz47f Qz2ff Qz2e4 Qz31f Qz7e Qz461 Qz50 Qz51 Qz2d7 Qz1c31 Qz5 Qz2d4 Qz96d Qz64.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma optional_refund_length {F}(s t:state 64 F) ev:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(refund_if_charged,s)=(None,t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
unfold gas_cell;apply Other;intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
Qed.

Lemma reject_branch_length {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(reject_branch,s)=(Some(panSem.Return rv),t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(phrase_length reject_push_tail w t ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Gap (proj1 Iw) Push Logic.I).
rewrite(optional_refund_length v w ev Mv Fr (proj1(proj1(proj1 Iv))) Cond).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold gas_cell;rewrite Other,Keep by(intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
Qed.

Theorem rejected_generic_result {F}(a s t:state 64 F) ev rec flag gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->observed_equal a s ev rec ->len_aligned s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
launch_result a t ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject.
destruct(rejected_generic_light s t ev rec flag M Fr Gap Sx Run Reject)as(_ & ((Et & Rt & _) & _) & Keep).
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split.
- apply(len_aligned_keep s t ev Len).
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(rejected_call_before_message s t ev empty flag(proj1 M)Ev Empty Run Reject)as(_ & u & last & At & Branch & End & Gl & Mem).
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in In|-*;tauto. }
rewrite(f_equal (@memory 64 _)End:memory t=memory last).
transitivity(gas_cell u ev 32).
+ exact(reject_branch_length u last ev rec flag (path_mapped _ _ _ _ M At) Fr Gap (proj1 Iu) Branch).
+ apply Mem;intros i I E;cbn[List.In]in I;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
- left;exact(conj Et(conj Rt(N.le_trans _ _ _ (rejected_generic_credit s t ev rec flag gas M Fr Gap Sx Gas Run Reject) Budget))).
Qed.

Lemma started_bank_keep {F}(s t o:state 64 F) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words o s ev rec ->evaluate(Qz1c39.after_started,s)=(r,t) ->launch_flow r ->bank_words o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>bank_words o x ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(bank_words_data o x y ev rec E B)).
assert(Calls:forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation Qz1c39.after_started s Q site f args)
by(intros site f args Se Here;exact(banked_stack_invocation Qz1c39.after_started s o ev rec site f args M Fr Gap Se Here)).
exact(checked_effects_sound Qz1c39.after_started s Q Transfer _(checked_function_invocation Qz1c39.after_started s Q Transfer stack_effect Calls M 1)M Qz1c39.after_started started_tail_checked s r t(reached_root _ _)Qs Run Flow).
Qed.

Theorem rejected_launch_result {F}(a s t post fin y:state 64 F) ev rec flag gas value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
has_word s(strlit "gas")gas ->observed_equal a s ev rec ->len_aligned s ev ->
spendable s ev+w2n gas<=spendable a ev ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
state_frame post=state_frame t ->mapped post ->
evaluate(Qz1c39.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->launch_result a y ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject Fp Mp Tail Fy.
destruct(rejected_generic_result a s t ev rec flag gas M Fr Gap Sx Gas Obs Len Budget Run Reject)as(Watch & Al & _).
pose proof(proj1(proj2(rejected_generic_light s t ev rec flag M Fr Gap Sx Run Reject)))as St.
assert(B:bank_words a post ev rec)by(change(bank_words a (state_frame post) ev rec);rewrite Fp;exact(conj St Watch)).
destruct(started_bank_keep post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E & R & _) & _) & W).
change(launch_result a (state_frame y) ev rec);rewrite Fy.
split;[exact W|split].
- refine(len_aligned_keep post fin ev _ (phrase_length _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap (proj1 B) Tail Logic.I)).
change(len_aligned(state_frame post)ev);rewrite Fp;exact Al.
- left;refine(conj E(conj R _)).
assert(Static:checked_effects(effect_function neutral_stack_call 1)Qz1c39.after_started=true)by reflexivity.
pose proof(proj2(neutral_stack_phrase _ _ _ ev rec _ _ Static Mp Fr (proj1(proj1 B)) Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
change(spendable(state_frame post)ev<=spendable a ev);rewrite Fp.
exact(N.le_trans _ _ _ (rejected_generic_credit s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget).
Qed.
End Qz2773.

Module Qz2774.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2737 Qz2773 Qz2c8 Qz101c Qz256 Qzd95 Qz3 Qz1 Qz13d2 Qz13ce Qzfad Qze5 Qzf67 Qz473 Qz1c39 Qz191 Qz17 Qz971 Qz63 Qz2ff Qz10 Qzf54 Qz7e Qz50 Qz51 Qz255 Qz19b Qz5 Qz2d4 Qz96d.
Open Scope N_scope.
Import ListNotations.
Import finite_map.
Local Opaque evaluate source_work guest_table function_body.
Import asm.

Definition forwarded_field:exp 64:=RField 1 (Var Local(strlit "mcg")).

Lemma generic_forwarded_actual {F}(s:state 64 F) args vs p ls rt:
List.nth_error args 0=Some forwarded_field ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists gas,eval s forwarded_field=Some(ValWord gas) /\FLOOKUP ls(strlit "gas")=Some(ValWord gas).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v0 as[[gas]| |];try discriminate ty0.
destruct(Qz101c.mmap_nth _ _ _ _ _ Eval First)as(rv & [= <-] & Arg).
exists gas;split;[exact Arg|reflexivity].
Qed.

Theorem quiet_return_meter {F} op(a h t:state 64 F) ev rec ret:
let p:=function_body(opcode_decl op) in
(op=244 \/op=250) ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
(forall site pre gas,
caller_path started_mark (started_site p) site p h ->
evaluate(started_prefix p,h)=(None,pre) ->memory_globals pre=memory_globals site ->
eval site forwarded_field=Some(ValWord gas) ->
executing_stack_state site ev rec /\observed_equal a site ev rec /\len_aligned site ev /\
spendable site ev+w2n gas+2<=spendable a ev) ->
(forall en mid gas,reached p h begin_generic en ->quiet_generic_arguments en ->
has_word en(strlit "gas")gas ->executing_stack_state en ev rec ->observed_equal a en ev rec ->
len_aligned en ev ->spendable en ev+w2n gas+2<=spendable a ev ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
launch_result a mid ev rec) ->
launch_result a t ev rec.
Proof.
intros p Kind M Fr Gap Run Prefix Launched.
assert(Actual:fst(started_parts p)=fst(started_parts(operand_suffix op)))by(unfold p;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))Qz1c39.after_started))by(unfold p;destruct Kind as[->| ->];reflexivity).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root p h)Run)as(site & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a0 & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:state_frame t=state_frame fin).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
assert(First:List.nth_error(fst(started_parts p))0=Some forwarded_field)by(unfold p;destruct Kind as[->| ->];reflexivity).
rewrite(reached_code _ _ _ _ Site),(proj1 M)in Look.
destruct(generic_forwarded_actual site _ _ _ _ _ First Args Look)as(gas & Arg & Gas).
assert(Path0:caller_path started_mark (started_site p) site p h).
{ unfold started_site,started_parts;rewrite Cut;exact Path. }
destruct(Prefix site pre gas Path0 Exec Data Arg)as(Live & Obs & Len & Pay).
set(en:=set_locals ls(dec_clock site))in *.
assert(Stack:executing_stack_state en ev rec)by exact(executing_stack_data site en ev rec eq_refl Live).
destruct(classical_dec(flag=ValWord(n2w 1)))as[->|Reject].
- assert(Same:fin=empty_locals post)by(apply(started_skip _ _ ret);[unfold post,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]).
change(launch_result a (state_frame t) ev rec);rewrite End,Same.
exact(Launched en mid gas R Q Gas Stack Obs Len Pay Body).
- exact(rejected_launch_result a en mid post fin t ev rec flag gas ret (path_mapped _ _ _ _ M R) Fr Gap Stack Gas Obs Len
(N.le_trans _ _ _ (N.le_add_r _ 2) Pay) Body Reject eq_refl Mp Tail End).
Qed.
End Qz2774.

Module Qz2775.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4bf.
Import Qz63 Qz162 Qz181c Qz1098 Qz1094 Qz1093 Qz4da Qz31f Qz181b Qz2fc Qz46b Qz99b Qzc7e Qzc80 Qzfe2 Qzfe7 Qz19b Qzfe3 Qz516 Qz159 Qz1a3.
Import extra.
Example ordinal_transaction_origin:
forallb(cut_entry process_body_mark transaction_route_mark(fun _=>true))(functions guestAst)=true /\
before_cut process_body_mark transaction_route_mark(fun _=>true) Qz1d.entry_call=true /\
before_cut process_body_mark transaction_route_mark(fun _=>true) invoke_message=false /\
guest_sites process_body_mark Qz1d.entry_call=[tx_body].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem receipt_store_allocation_path {F} high (start callsite ret u:state 64 F) out:
mapped start ->code ret=guest_table ->reached Qz1d.entry_call start invoke_message callsite ->
reached receipt_prefix(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(receipt_field_address high)(receipt_field_source high))u ->
exists pub a arr n j,
reached Qz1d.entry_call start receipt_tail a /\child_run receipt_alloc pub receipt_tail a /\reached receipt_tail a invoke_message callsite /\
has_word a(strlit "rcs")arr /\heap_ptr_at a(heap_next arr(array_bytes n)) /\
(w2n arr<=w2n heap_limit ->w2n arr+w2n(array_bytes n)<=w2n(heap_next arr(array_bytes n))<=w2n heap_limit) /\
reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")n /\heap_ptr_at pub arr /\
(w2n arr<=w2n heap_limit ->w2n arr+w2n(array_bytes n)<=w2n heap_limit) /\
has_word u(strlit "index")(n2w j) /\j<=transaction_capacity /\j<w2n n.
Proof.
intros M Cr Call At;destruct ordinal_transaction_origin as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Call)as(p & en & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as In;rewrite Only in In;destruct In as[<-|[]].
destruct receipt_index_checks as(Ex & Check & Slot & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _ (proj1(path_mapped _ _ _ _ M Seen)) Path eq_refl)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way Slot)as Name.
pose proof(reached_receipt_index high (set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) u Cr At)as Name2.
cbn [set_var set_locals locals] in Name2;rewrite FLOOKUP_UPDATE in Name2.
destruct(reached_transaction_history_path start en M Seen)as(init & head & j & ls & rv & last & Visit & Through & Past & On & Id & Cap & _).
destruct(count_publication_origin start init M Visit)as(pub & P & Steps & Same).
pose proof Steps as View;cbn [publication_to_loop spine_route receipt_alloc] in View.
destruct View as(q & a & [= <-] & Edge & Tail).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[count_bytes]receipt_tail)pub receipt_tail a)in Edge.
assert(Cp:=proj1(path_mapped _ _ _ _ M P)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ pub a (proj1 array_loop_path) Cp Edge)
as(body & ls0 & rt & val & z & (vs & A & L & _) & Run & Caller).
destruct(count_bytes_read _ _ A)as(n & Ntx & ->).
unfold lookup_code in L;rewrite Cp,alloc_lookup_fields in L;destruct(_ && _)%bool in L;
[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (array_bytes n) val Cp eq_refl Run)as(arr & Ptr & Bound & Top & Val & _ & G)end.
assert(Route:reached receipt_tail a invoke_message callsite).
{ eapply reached_trans;[exact(route_reaches _ _ _ _ _ Tail)|eapply reached_trans;[exact Through|exact Path]]. }
exists pub,a,arr,n,(N.of_nat j);split;[eapply reached_child;eassumption|split;[exact Edge|split;[exact Route|]]].
split;[rewrite Caller,Val;apply bind_same|split;[rewrite Caller;unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity|split;[auto|]]].
split;[exact P|split;[exact Ntx|split;[exact Ptr|split;[intros H;specialize(Bound H);lia|split;[unfold has_word;rewrite Name2,Name;exact Id|split;[exact Cap|]]]]]].
apply(active_prefix_ordinal start init head j n M Visit Past);[unfold has_word;rewrite Same;exact Ntx|exact On].
Qed.
Theorem receipt_store_allocation {F} high (start callsite ret u:state 64 F) out:
mapped start ->code ret=guest_table ->reached Qz1d.entry_call start invoke_message callsite ->
reached receipt_prefix(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(receipt_field_address high)(receipt_field_source high))u ->
exists pub arr n j,reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")n /\heap_ptr_at pub arr /\
(w2n arr<=w2n heap_limit ->w2n arr+w2n(array_bytes n)<=w2n heap_limit) /\
has_word u(strlit "index")(n2w j) /\j<=transaction_capacity /\j<w2n n.
Proof.
intros M Cr Call At;destruct(receipt_store_allocation_path high start callsite ret u out M Cr Call At)
as(pub & a & arr & n & j & _ & _ & _ & _ & _ & _ & Fields).
exists pub,arr,n,j;exact Fields.
Qed.
Theorem receipt_store_ordinal {F} high (start callsite ret u:state 64 F) out:
mapped start ->code ret=guest_table ->reached Qz1d.entry_call start invoke_message callsite ->
reached receipt_prefix(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))
(Store(receipt_field_address high)(receipt_field_source high))u ->
exists pub n j,reached Qz1d.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")n /\
has_word u(strlit "index")(n2w j) /\j<=transaction_capacity /\j<w2n n.
Proof.
intros M Cr Call At;destruct(receipt_store_allocation high start callsite ret u out M Cr Call At)
as(pub & arr & n & j & P & Ntx & _ & _ & Id & Cap & Count).
exists pub,n,j;auto 8.
Qed.
End Qz2775.

Module Qz2776.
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
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1a3 Qz1d.
Import alignment.
Import Qz19aa Qzc7f Qzc79 Qz9ff Qz6e2 Qzf Qz31c Qz2f5.
Import Qzc7a Qzc7c Qz4be Qz46c Qz3a6.
Import Qz248 Qz46b Qz2775 Qz181c Qz181b Qz2c8 Qz19b Qz249 Qz191 Qz4da Qz31f.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qzce6 Qz1c7 Qzd22 Qzd20 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz249 Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz1565 Qz996 Qz19b Qz191 Qz4da Qz1a2.

Open Scope N_scope.

(* A caller path stays a caller path under a new mark that is never true where the old one is false. *)
Lemma caller_path_retag {F}(m1 m2:prog 64->bool)(target:prog 64)(u:state 64 F)(p:prog 64)(s:state 64 F):
caller_path m1 target u p s ->m2 target=true ->
(forall q,List.In q(Qz1247.subs p) ->m2 q=true ->m1 q=true) ->caller_path m2 target u p s.
Proof.
induction 1 as[Mk|k sh e b s v Mf Ev Sh R IH|a b s mid Mf Ev R IH|k sh f args q s pc ls rt v mid Mf En Ev S1 S2 R IH];intros M2 C.
- apply at_mark;exact M2.
- assert(N:m2(Dec k sh e b)=false).
{ destruct(m2(Dec k sh e b))eqn:E;[rewrite(C _(Qz1247.subs_refl _)E)in Mf;discriminate|reflexivity]. }
eapply after_dec;[exact N|exact Ev|exact Sh|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qz1247.subs];right;exact I].
- assert(N:m2(Seq a b)=false).
{ destruct(m2(Seq a b))eqn:E;[rewrite(C _(Qz1247.subs_refl _)E)in Mf;discriminate|reflexivity]. }
eapply after_seq;[exact N|exact Ev|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qz1247.subs];right;apply in_app_iff;right;exact I].
- assert(N:m2(DecCall k sh f args q)=false).
{ destruct(m2(DecCall k sh f args q))eqn:E;[rewrite(C _(Qz1247.subs_refl _)E)in Mf;discriminate|reflexivity]. }
eapply after_bind;[exact N|exact En|exact Ev|exact S1|exact S2|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qz1247.subs];right;exact I].
Qed.

Lemma caller_path_seq_inv {F}(m:prog 64->bool)(target:prog 64)(u:state 64 F)(a b:prog 64)(s:state 64 F):
caller_path m target u(Seq a b)s ->m(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path m target u b mid.
Proof.
intros C Mf;remember(Seq a b)as p0 eqn:Ep.
destruct C as[Mk|k sh e b0 s0 v Mf0 Ev Sh R|a0 b0 s0 mid Mf0 Ev R|k sh f args q s0 pc ls rt v mid Mf0 En Ev S1 S2 R];try discriminate Ep.
- congruence.
- injection Ep as -> ->;exists mid;exact(conj Ev R).
Qed.

Lemma tx_body_split:tx_body=Seq Qz996.fresh_tx_call(transaction_after_fresh false).
Proof. vm_compute;reflexivity. Qed.
Lemma route_mark_tx_body:transaction_route_mark(Seq Qz996.fresh_tx_call(transaction_after_fresh false))=false.
Proof. vm_compute;reflexivity. Qed.
Lemma binding_invoke:process_message_binding invoke_message=true.
Proof. vm_compute;reflexivity. Qed.
Lemma retag_check:List.forallb(fun q=>negb(process_message_binding q)||transaction_route_mark q)(Qz1247.subs(transaction_after_fresh false))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma retag_prop q:List.In q(Qz1247.subs(transaction_after_fresh false)) ->process_message_binding q=true ->transaction_route_mark q=true.
Proof.
intros I B;pose proof(proj1(forallb_forall _ _)retag_check q I)as X;cbv beta in X;rewrite B in X;exact X.
Qed.

(* Any reached invoke_message site lies in a transaction: a reached tx_body entry, its fresh call, and a process_message_binding caller path. *)
Theorem invoke_site_origin {F}(start site:state 64 F):
mapped start ->reached Qz1d.entry_call start invoke_message site ->
exists en mid,reached Qz1d.entry_call start tx_body en /\
evaluate(Qz996.fresh_tx_call,en)=(None,mid) /\
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid.
Proof.
intros M Site.
destruct ordinal_transaction_origin as(Closed & Root & Bad & Only).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Site)as(p & en & Mark & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
destruct receipt_index_checks as(Ex & Check & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _ (proj1(path_mapped _ _ _ _ M Seen)) Path eq_refl)as Way.
rewrite tx_body_split in Way.
destruct(caller_path_seq_inv _ _ _ _ _ _ Way route_mark_tx_body)as(mid & Ev & R).
exists en,mid;split;[exact Seen|split;[exact Ev|]].
exact(caller_path_retag transaction_route_mark process_message_binding _ _ _ _ R binding_invoke retag_prop).
Qed.
End Qz2776.

Module Qz2777.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18a Qz23ee Qz2774 Qz247 Qz1bdb Qz24c Qzdb Qz3 Qz1 Qz126 Qze5 Qz4d Qz4c Qz7f Qzd8a Qz473 Qz2776 Qz191 Qz17 Qz11e Qz180 Qz195 Qz10 Qz7e Qz51 Qz255 Qz24d Qz5 Qzc Qz2cd Qz2d4 Qz24b Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma reserve_binding_path {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b) s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path mark target u b (set_var key v (set_locals(locals s)mid)) /\
reached (DecCall key sh f args b) s b (set_var key v (set_locals(locals s)mid)).
Proof.
intros Off P;inversion P;subst;try congruence.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eassumption|]]].
eapply reached_child;[apply reached_root|eapply continuation_run;first [eassumption|reflexivity]].
Qed.

(* Use the actual path to generic_call, so the reserved amount belongs to
   the same invocation as the value forwarded to the callee. *)
Theorem reserve_path_credit {F}(s site:state 64 F) target tail ev request:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "gw")request ->
caller_path started_mark target site (reserve_site tail) s ->
exists next child,caller_path started_mark target site tail next /\
FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
reached (reserve_site tail) s tail next /\active_child next ev /\spendable next ev+w2n child=spendable s ev.
Proof.
intros M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold reserve_site in Path.
destruct(reserve_binding_path started_mark target site s (strlit "mcg") (Comb [One;One]) (strlit "calculate_message_call_gas") reserve_args (Seq charge_reserved tail) eq_refl Path)as(pc & ls & rt & v & mid & (vs & A & L & _) & Calc & More & Visit).
cbn [reserve_args OPT_MMAP] in A;change (eval s zero_value_expr) with (Some zero_value) in A;
change (eval s (loc "gw")) with (FLOOKUP(locals s)(strlit "gw")) in A;rewrite Gw in A.
destruct(eval s (gas_load(strlit "ev") 64)) as [val|] eqn:G;[|discriminate A].
destruct(read_one_scalar _ _ _ G) as ([left] & ->);injection A as <-.
fold (ValWord left) in L;rewrite C in L;pose proof (reserve_lookup request left) as RL; rewrite RL in L;injection L as <- <- <-.
destruct(reserve_amount (dec_clock s) mid request left v C Calc) as (child & -> & Clamp & Frame).
unfold memory_globals in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc) as Cm;change (code mid=code s) in Cm.
set (cont:=set_var (strlit "mcg") (panSem.RStruct[ValWord child;ValWord child]) (set_locals (locals s) mid)) in *.
destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(source_work_total statement_steps charge_reserved cont)as(j & W).
destruct(discard_returned_grade cont next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & Args & Look & Pay & _ & -> & _).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child])) by
(unfold cont;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [OPT_MMAP eval loc] in Args;rewrite Mcg in Args;injection Args as <-.
change (code cont) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals cont)paid),child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Calc M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter entry paid ev before child rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+w2n child=spendable s ev).
rewrite(charge_spendable entry paid ev child rv Mid Fr E eq_refl Pay).
change(spendable mid ev=spendable s ev);unfold spendable,Qz2cd.cell_nat,gas_cell.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qz2777.

Module Qz2778.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18a Qz123 Qz2777 Qz247 Qz127 Qz1bdb Qz24c Qzdb Qz1c2a Qz3 Qz1 Qz126 Qze5 Qzd8a Qzd7 Qz2776 Qz191 Qz17 Qz2ff Qz10 Qz7e Qz51 Qz1a3 Qz5 Qzc Qz2cd Qz2d4 Qz24a Qz24b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma access_need_credit {F} target (s site:state 64 F) ev access tail:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "access_cost")access ->
caller_path request_mark target site (access_need tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (access_need tail) s tail next /\active_child next ev /\spendable next ev+w2n access<=spendable s ev.
Proof.
intros M Fr Act A Path.
pose proof(proj1 M)as C.
unfold access_need in Path.
destruct(reserve_binding_path request_mark target site s (strlit "need") One (strlit "add_sat")
[fee_local "access_cost";RField 0 (fee_local "x")] (Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) tail)
eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(arithmetic_functions_sound 1 _ Check _ _ _ _ D (set_locals ls (dec_clock s)) _ _ C Call)as Frame.
unfold memory_globals in Frame;injection Frame as Mem Gl.
cbn [OPT_MMAP] in Args;change (eval s (fee_local "access_cost")) with (FLOOKUP(locals s)(strlit "access_cost")) in Args;rewrite A in Args.
destruct(eval s (RField 0 (fee_local "x"))) as [memory_cost|];[|discriminate Args];injection Args as <-.
assert (Found:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct (sat_lower entry mid access val ltac:(unfold has_word;change (FLOOKUP ((FEMPTY |+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity) Call) as (fee & -> & Bound) end.
set (entry:=set_var (strlit "need") (ValWord fee) (set_locals (locals s) mid)) in *.

destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(next & Charge & Rest).
destruct(source_work_total statement_steps (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) entry)as(j & W).
destruct(discard_returned_grade entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert (Need:has_word entry (strlit "need") fee) by (unfold has_word,entry;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn [fee_local eval extra.OPT_MMAP] in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call) as Cm;change (code mid=code s) in Cm.
change (code entry) with (code mid) in Look;rewrite Cm,C,literal_charge_lookup in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
assert(E:active_child mid ev)by(unfold active_child;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(regular_slot_defined _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(active_child mid e)in Ptr;unfold active_child in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(charge_spent_counter debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(active_child paid ev);unfold active_child;rewrite Gp;exact E.
- change(spendable paid ev+w2n access<=spendable s ev).
apply N.le_trans with (spendable paid ev+w2n fee);[lia|].
rewrite(charge_spendable debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qz2cd.cell_nat,gas_cell.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Lemma access_region_credit {F} target (s site:state 64 F) ev tail:
mapped s ->frame_record ev ->active_child s ev ->
caller_path request_mark target site (access_region tail) s ->
exists next,caller_path request_mark target site tail next /\
reached (access_region tail) s tail next /\active_child next ev /\spendable next ev+100<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold access_region in Path.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(init & [= <-] & SeqPath).
set(first:=set_var (strlit "access_cost")(ValWord(n2w 100)) s) in *.
assert (First:reached (access_region tail) s (Seq switch_access (access_need tail)) first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(caller_path_seq_inv _ _ _ _ _ _ SeqPath eq_refl)as(after & Step & Next).
pose proof (reached_child _ _ _ _ _ _ First (seq_right_run _ _ _ _ Step)) as Rafter.
assert(A:memory_globals after=memory_globals s /\exists fee,has_word after(strlit "access_cost")fee /\100<=w2n fee).
{
rewrite (evaluate_eqn switch_access) in Step;unfold switch_access at 1 in Step;cbn [evaluate_body] in Step.
destruct(eval first _) as [[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _) in Step.
- rewrite (evaluate_eqn (panLang.Assign _ _ _)) in Step;cbn [evaluate_body eval] in Step;
destruct (is_valid_value _ _ _ _) in Step;[|discriminate Step].
injection Step as <-.

split;[reflexivity|exists(n2w 3000);split;[|vm_compute;discriminate]].
unfold has_word;cbn [set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Step;injection Step as <-.
split;[reflexivity|exists(n2w 100);split;[|vm_compute;discriminate]].
unfold has_word,first;cbn [set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same & fee & Bind & Floor).
assert(E:active_child after ev)by(unfold active_child;rewrite(f_equal snd Same:globals after=globals s);exact Act).
destruct(access_need_credit _ _ _ _ _ _ (path_mapped _ _ _ _ M Rafter) Fr E Bind Next)as(u & Walk & R & Eu & Paid).
exists u;split;[exact Walk|split;[exact(reached_trans _ _ _ _ _ _ Rafter R)|split;[exact Eu|]]].
unfold spendable,Qz2cd.cell_nat,gas_cell in Paid|-*;rewrite(f_equal fst Same:memory after=memory s)in Paid;lia.
Qed.
End Qz2778.

Module Qz2779.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz191.
Open Scope N_scope.

(* Split the path that led to the actual handler site. The reflected check
   stops at either marker, so it cannot silently skip an earlier stop. *)
Lemma split_before_stop {F} (stop cut:prog 64->bool) target (site:state 64 F) body h first:
caller_path stop target site body h ->
prefix_target (fun p=>stop p || cut p) [] body=Some first ->stop first=false ->
exists x,caller_path cut first x body h /\caller_path stop target site first x.
Proof.
intros P;induction P;intros Check Before.
- destruct target;cbn[prefix_target]in Check;rewrite H in Check;injection Check as <-;congruence.
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Dec k sh e b))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_dec;eassumption].
+ destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_dec;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Seq a b))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_seq;eassumption].
+ destruct(_ && _)%bool in Check;[|discriminate].
destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_seq;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(DecCall k sh f args q))eqn:C.
+ injection Check as <-;exists s;split;[apply at_mark;exact C|eapply after_bind;eassumption].
+ destruct(IHP Check Before)as(x & A & B);exists x;split;[eapply after_bind;eassumption|exact B].
Qed.
End Qz2779.

Module Qz277a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2778 Qz2779 Qz2770 Qz1bdb Qz3 Qz1 Qze5 Qz248 Qzd8a Qz473 Qz191 Qz17 Qz2b6 Qz2ff Qz1a6 Qz7e Qz19b Qz1a3 Qz5 Qz2d4 Qz24a Qz24b Qz1877.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Access.
Context {F:Type} (ev:word 64).
Definition credit_rel (s t:state 64 F):=active_child s ev ->active_child t ev /\spendable t ev<=spendable s ev.
Lemma credit_refl s:path_rel credit_rel s s.
Proof. intros E;split;[exact E|reflexivity]. Qed.
Lemma credit_trans s u t:path_rel credit_rel s u->path_rel credit_rel u t->path_rel credit_rel s t.
Proof. intros A B E;destruct(A E)as(Eu & I);destruct(B Eu)as(Et & J);split;[exact Et|eapply N.le_trans;eassumption]. Qed.
Lemma charge_credit_call root(start:state 64 F):mapped start->frame_record ev->
rel_call_at credit_rel root start(strlit "charge_gas").
Proof.
intros M Fr s args p ls rt t val (vs & Args & Look & Clock) R Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 M)as Code.
assert(C:code s=guest_table) by (change(code (set_locals ls (dec_clock s))=guest_table);rewrite(reached_code _ _ _ _ R);exact Code).
assert(D:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context [if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as [_ Shape];apply bool_decide_spec in Shape.
inversion Shape as [|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as [[amount]| |];try discriminate Ty;injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(A:has_word entry (strlit "amount") amount) by (change(FLOOKUP (FEMPTY |+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).

change(credit_rel s t);intros E.
destruct(charge_gas_frame entry t ev val E Run)as(G & _).
split;[unfold active_child;rewrite G;exact E|].
pose proof(charge_spendable entry t ev amount val Me Fr E A Run)as Debit.
change(spendable t ev+w2n amount=spendable s ev)in Debit;lia.
Qed.
Definition before_access_calls (f:mlstring):bool:=existsb (fun x=>bool_decide (x=f))
(List.map strlit ["stack_pop";"to_address_masked";"extend_memory_cost2";"is_warm_address"]).


End Access.
End Qz277a.

Module Qz277b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz1be Qz2770 Qz1d7e Qz277a Qzdb Qz3 Qzfc9 Qz154 Qz16f5 Qz46 Qze5 Qzd8a Qz1688 Qz17 Qz2ff Qz1a6 Qz50 Qz5 Qz2cd Qz2d4 Qz1a8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma operand_credit {F} root (start:state 64 F) ev f:
mapped start ->frame_record ev ->before_access_calls f=true ->
rel_call_at (credit_rel ev) root start f.
Proof.
intros M Fr Name x args body ls rt z v En At Body.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 Mx)as C;change(code x=guest_table)in C.
change(credit_rel ev en z);intro Ev.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.pop_lookup)as ->.
destruct(active_frame_read en ev 16 Mx Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame en z ev sp v Ev Sp Body)as(G & _ & Words).
split;[unfold active_child;now rewrite G|].
unfold spendable,cell_nat,gas_cell;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
- assert(D:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.

assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[unfold active_child;rewrite(proj1(to_address_masked_writes en z ev v C Ev ltac:(lia)Body));exact Ev|].
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell en ev i).
{ intros i I;unfold gas_cell;apply(proj2(to_address_masked_writes en z ev v(proj1 Mx)Ev ltac:(lia)Body));rewrite frame_slot_offset by lia;lia. }
rewrite(spendable_fields en z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.

- assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(gas_cell en ev 32)as[len]eqn:R.
destruct(cost2_keep en z ev len v C Ev R Body)as(W & G).
split;[unfold active_child;now rewrite G|unfold spendable,cell_nat,gas_cell;now rewrite W].

- assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert (Has:@preserves_frame F (function_body guestFn_htab_has)).
{ eapply (@read_only_observation F _ (fun s=>s) (fun f=>bool_decide(f=strlit "htab_find_leaf") || bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as [G|G];apply bool_decide_spec in G;subst f.
- eapply (observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact leaf_preserves_frame].
- eapply (observed_guest_body _ [(strlit "a",One);(strlit "b",One);(strlit "n",One)] guestFn_memeq One);[vm_compute;reflexivity|exact comparison_preserves_frame]. }
assert (Warm:@preserves_frame F (function_body guestFn_is_warm_address)).
{ eapply (@read_only_observation F _ (fun s=>s) (fun f=>bool_decide(f=strlit "htab_has")));[|vm_compute;reflexivity].
intros f G;apply bool_decide_spec in G;subst f;eapply (observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_has One);[vm_compute;reflexivity|exact Has]. }

pose proof(Warm en z _ C Body)as Eq.
change(state_frame z=state_frame en)in Eq.
change(active_child (state_frame z) ev /\spendable (state_frame z) ev<=spendable en ev).
rewrite Eq;split;[exact Ev|reflexivity].
Qed.
End Qz277b.

Module Qz277c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qz464 Qz1be Qz21c4 Qz21c5 Qz1d6f Qz21c7 Qz223a Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1bed Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz7e Qz51 Qz843 Qz484 Qz255 Qz5 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition pricing_mark(p:prog 64):=match p with
| Seq _ (DecCall k _ _ _ _)=>bool_decide(k=strlit "dl")
| _=>false end.
Definition access_start f0:=before_mark pricing_mark(started_prefix(function_body f0)).
Definition access_bnd f:=setup_reader f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Lemma access_start_check f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
checked_extra_effects (fun _=>false)(effect_function access_bnd 5)(access_start f0)=true.
Proof. intros [->| ->];vm_compute;reflexivity. Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).

Lemma access_seed_step (e y:state 64 F) f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
Live e ->evaluate(access_start f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

refine(checked_extra_effects_sound _ e Live T _(checked_function_invocation _ _ Live T access_bnd _ M 5)M (fun _=>false) _ _ (access_start_check f0 Kind) e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold access_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_introl Chg) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
* exact(setup_stack o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M (or_intror Pop) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(setup_mask o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).

Qed.
End Prefix.
End Qz277c.

Module Qz277d.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz1be Qz277c Qz1d7c Qz1be5 Qz1bbd Qz3 Qzfc9 Qzfad Qzd91 Qz46 Qze5 Qz4c Qz2bf Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz7e Qz51 Qz843 Qz484 Qz5 Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition access_view {F}(o:state 64 F) ev rec(x:state 64 F):=rjbL o ev rec x /\len_aligned x ev.

Lemma access_view_keep {F} stmt (e y o:state 64 F) ev rec r:
checked_extra_effects launch_store(effect_function access_bnd 5)stmt=true ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view o ev rec e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->access_view o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=access_view o ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _ (I & L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(len_aligned_keep x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T access_bnd _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold access_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At (conj Ix Len) Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "charge_gas") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact(conj Ix Len)].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(aligned_writer _ e ev rec M Fe Gap site (strlit "stack_pop") args eq_refl Here x p ls rt r0 z At(conj Sx Len) Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
split.
2:{ apply(len_aligned_keep x z ev Len);apply Mem;left;rewrite frame_slot_offset by lia;lia. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].

- intros q Sp x r0 z At (Ix & Len) Body Fl;destruct q;try discriminate Sp.
split;[exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl)|].
apply(len_aligned_keep x z ev Len).
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e0)as[[[dst]| |]|]eqn:A,(eval x e1)as[v|]eqn:V;
try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sp Ev A V)as(i & wv & In & -> & ->).

apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body))).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;cbn in In;destruct In as[<-|[<-|[]]];discriminate.
Qed.

Lemma access_view_data {F}(o x y:state 64 F) ev rec:
memory_globals y=memory_globals x ->access_view o ev rec x ->access_view o ev rec y.
Proof.
intros E (I & L);split;[exact(rjbL_data o x y ev rec E I)|].
apply(len_aligned_keep x y ev L);now rewrite(f_equal fst E:memory y=memory x).
Qed.

Lemma access_start_view {F}(h y o:state 64 F) ev rec f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->access_view o ev rec h ->
evaluate(access_start f0,h)=(None,y) ->access_view o ev rec y.
Proof.
intros Kind M Fr Gap H E.
assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(access_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h y o ev rec None Check M Fr Gap H E Logic.I).
Qed.
End Qz277d.

Module Qz277e.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz31f Qz248 Qz191 Qz2b6 Qz7e Qz50 Qz5.
Open Scope N_scope.


Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,state_frame y=state_frame x ->P x ->P y.
Definition price_call_at root (start:state 64 F) f:=forall site s args p ls rt t v,
calls_here site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->P t.
Local Opaque evaluate guest_table.
Lemma straight_price_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->price_call_at root start f)
p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn [straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as <-;trivial.
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s)) as [[r|] u] eqn:Run;[discriminate|].
intro Ps;
eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s e) as [[[w]| | ]|] eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run _ _ _ _ _ Guard)) as At.
destruct(negb _) eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as [[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate];destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:Look;[|discriminate].
destruct(clock s=?0) eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] u] eqn:Run;[destruct r|];try discriminate.
destruct(negb _) eqn:Shape;[discriminate|];injection E as <-.
assert(Enter:entry_call s m l body ls rt) by (exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u (set_locals (locals s) u) eq_refl (env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
Qed.

Lemma prefix_price_sound root (start:state 64 F) allow
(env:forall f,allow f=true ->price_call_at root start f) mark target u p s:
caller_path mark target u p s -> prefix_gas mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn [prefix_gas] in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply (Data s);[reflexivity|exact Ps]].
- cbn [prefix_gas] in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as [A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply straight_price_sound;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn [prefix_gas] in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as [A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply (Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End Qz277e.

Module Qz277f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz2241 Qz2316 Qz21c8 Qz225a Qz232e Qz21c1 Qz2251 Qz236d Qz2255 Qz238d Qz223f Qz224f Qz224e Qzd62 Qz3 Qzf91 Qzf8d Qz13d6 Qz13ce Qze5 Qzd57 Qz45b Qzf42 Qz17 Qz11d3 Qz2ff Qz31f Qz7e Qz50 Qz255 Qz5 Qzf70 Qz1a2 Qz2077 Qz2075 Qz5f Qz64.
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

Definition pricing_write (h:S) f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
calls_here site f args ->reached(started_prefix(function_body f0))h site x ->
Live ev rec (ev+n2w 112)%w x ->Qz7e.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec (ev+n2w 112)%w z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Lemma quiet_price_writers h f0 ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->

w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->

root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->(forall q,w2n rec<=w2n q ->memory z q=memory x q)) ->

pricing_write h f0 ev rec.
Proof.
intros Kind H Before After Arena M Fr Gap Stack Init Safe Price Lookup.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(quiet_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|intros q Q;apply High;pose proof(executing_stack_floor x ev rec (proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(started_prefix(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(price_suffix en z val (fun y=>Live ev rec a y /\(forall q,w2n rec<=w2n q ->memory y q=memory x q)) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(executing_stack_floor s ev rec Stack);lia].
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp).

Qed.
End Loss.
End Qz277f.
