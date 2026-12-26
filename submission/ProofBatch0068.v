From Candidate Require Import ProofBatch0067 ProofBatch0054 ProofBatch0053 ProofBatch0051 ProofBatch0023 ProofBatch0003 ProofBatch0002 ProofBatch0000 ProofBatch0011 ProofBatch0046 ProofBatch0039 ProofBatch0021 ProofBatch0004 ProofBatch0006 ProofBatch0047 ProofBatch0040 ProofBatch0037 ProofBatch0012 ProofBatch0038 ProofBatch0045 ProofBatch0029 ProofBatch0036 ProofBatch0044 ProofBatch0033 ProofBatch0052 ProofBatch0024 ProofBatch0028 ProofBatch0035 ProofBatch0013 ProofBatch0048 ProofBatch0001 ProofBatch0020 ProofBatch0010 ProofBatch0060 ProofBatch0042 ProofBatch0026 ProofBatch0007 ProofBatch0049 ProofBatch0025 ProofBatch0063 ProofBatch0055 ProofBatch0014 ProofBatch0032 ProofBatch0005 ProofBatch0066 ProofBatch0009 ProofBatch0056 ProofBatch0034 ProofBatch0018 ProofBatch0050 ProofBatch0022 ProofBatch0058 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module Qz1480.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1439 Qzdda Qzd75 Qzd74 Qzc2d Qzd73 Qzd5c Qzd57 Qz2ff Qzddf Qz7e Qz50 Qz17 Qz1d Qz162 Qz4b Qzd60 Qz9fd Qz67b Qz1 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz147f Qzc2d Qzdd9 Qzddb.
Theorem withdrawal_set_before_target {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n cell ->w2n cell+8<=w2n dest ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Floor End.
destruct State as(hp & a & d & e & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & First & Second & Rd & Wr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In (address_table dest arrays)(withdrawal_table_list w a d e)).
{ destruct Dest as[->|[->| ->]];[exists a|exists d|exists e];cbn[withdrawal_table_list List.In];auto. }
destruct Sel as(arrays & In).
pose proof(proj1(proj1 Gr _ In))as Ready.
apply(set_before_instance s t hp (address_table dest arrays) key val ret Ready H Al Cap);try assumption.
- unfold sourceBase in Low;lia.
- change(w2n key+20+7<=w2n dest);destruct Dest as[->|[->| ->]];lia.
Qed.
Theorem withdrawal_tx_jset_word {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Start End.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & Blo & Log & Past & Gap & Fit & _ & _ & _ & Rd & Wr & Sg & Top & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;repeat destruct Mem as[<-|Mem];try contradiction;rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as W.
change(memory(state_frame t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell).
rewrite(withdrawal_set_before_target en fin bo arr idx w dest key val rv cell (path_mapped _ _ _ _ M Site)
W (or_intror Dest) Low High Te Ke Ve Call ltac:(lia) ltac:(destruct Dest as[->| ->];lia)).
apply Write;lia.
Qed.
Import extra.
Import panLang.
Import Qz2a0 Qzde4 Qzde3 Qz8c Qz7f Qzdb Qza12 Qzde1 Qz684.
Lemma withdraw_write_descriptor_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run After Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(withdrawal_tx_jset_word en z bo arr idx w _ addr val rv cell M S (or_intror eq_refl) Lo End eq_refl eq_refl eq_refl Body After Before).
Qed.
Lemma set_account_descriptor_word {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
change(memory(state_frame t)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End);exact(withdraw_write_descriptor_word s u bo arr idx w (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val cell M W Lo Hi A V Call After Before).
Qed.
Lemma set_account_call_descriptor_word {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(set_account_descriptor_word en fin bo arr idx w addr val rv cell Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E After Before).
Qed.
End Qz1480.

Module Qz1481.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzddb.
Import Qz1480 Qzde3 Qz8c.
Lemma withdrawal_read_mark_before_target {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
f<>TransactionWrite ->88<=w2n cell ->w2n cell+8<=w2n(writer_table w f) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(withdrawal_set_before_target en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qz1481.

Module Qz1482.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1481 Qz1439 Qz147e Qzddb Qzd75 Qzd74 Qzc2d Qzd73 Qzd5c Qzd57 Qz17 Qz1d Qz162 Qz4b Qzd60 Qz9fd Qz67b Qz1 Qz5 Qz3 Qz9f7 Qz39b Qz66d.
Open Scope N_scope.
Definition withdrawal_block_gap {F}(s:state 64 F)w (bo:word 64):=forall hp arrays,
heap_ptr_at s hp ->instance_ready s hp(address_table(w_bt w)arrays) ->
forall b len,instance_segments(address_table(w_bt w)arrays)b len ->
w2n b+len<=w2n(w_log w) \/w2n bo<=w2n b.
Theorem withdrawal_block_set_word {F}(s t:state 64 F)bo arr idx w key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->withdrawal_block_gap s w bo ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")(w_bt w) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Gap Low Bound T K V Run Before After.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & Buf & Log & Past & Out & Tx & _ & _ & _ & Rd & Wr & Stor & Top & _ & _ & _ & _ & _ & _ & _ & Gr).
set(r:=address_table(w_bt w)a).
assert(Member:List.In r(withdrawal_table_list w a d e))by(left;reflexivity).
pose proof(proj1 Gr r Member)as(Ready & Old).
set(region:=fun(b:word 64)(n:N)=>withdrawal_owned w bo arr b n \/(b=w_log w /\n=w2n bo-w2n(w_log w))).
assert(G:instance_group s hp region[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]] Ne;contradiction].
intros b n c k [O|(-> & ->)] S;[exact(Old b n c k O S)|].
destruct(Gap hp a Hp Ready c k S);unfold segment_apart;lia. }
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds.
destruct(insert_in_table_group s t hp region r [] key val ret G ltac:(intros q [])
ltac:(intros b n [O|(-> & ->)];[exact(Bounds b n O)|change journal_bytes with 16777216 in Past;lia])
ltac:(intros x Read;destruct(withdrawal_key_segment w bo arr key Low Bound x Read)as(b & n & O & C);
exists b,n;split;[left;left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia) Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
apply(Frame (w_log w)(w2n bo-w2n(w_log w)) cell);[left;right;auto|unfold contained_word;lia].
Qed.
Import extra.
Import panLang.
Import Qzde3 Qz8c Qzde1 Qza12 Qzdb Qz684 Qz7f Qz2a0.
Lemma withdrawal_block_mark_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=BlockRead in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_block_gap s w bo ->w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Gap Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(withdrawal_block_set_word en z bo arr idx w addr val rv cell M S Gap Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qz1482.

Module Qz1483.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz147e Qz146e.
Import Qz1481 Qz1482.
Theorem withdrawal_optional_from_block_mark {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
88<=w2n cell ->w2n cell+8<=w2n(w_rd w) ->
(forall en f r,reached opt s (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
has_word en(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return r),f) ->
memory f cell=memory en cell) ->

(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before BlockMark Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(withdrawal_read_mark_before_target s u bo arr idx w TransactionRead keyexp one addr(n2w 1)cell M W Lo Hi A eq_refl Mark ltac:(discriminate) Base Before)as Keep.
rewrite <-Keep;pose proof(withdraw_write_return s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- change(memory(state_frame t)cell=memory(state_frame u)cell);rewrite Frame;reflexivity.
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(tables_at_frame u m _ _ _ _ Frame U)as Wm.
pose proof(withdrawal_read_mark_before_target m z bo arr idx w TransactionRead keyexp one addr(n2w 1)cell Mm Wm Lo Hi Key eq_refl Again ltac:(discriminate) Base Before)as KeepZ.
pose proof(withdraw_write_return m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm Wm Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
change(memory(state_frame t)cell=memory(state_frame u)cell);rewrite Final,<-Frame;change(memory fin cell=memory m cell);rewrite <-KeepZ.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ change(memory(state_frame fin)cell=memory(state_frame z)cell);rewrite Same;reflexivity.
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(tables_at_frame z en _ _ _ _ Entry Zt)as We.
pose proof(withdraw_record_read en f bo arr idx w addr r Me We Lo Hi Ae Record)as Ft.
pose proof(BlockMark en f r Site We Ae Record)as Marked.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
pose proof(Witness before last v Visit(tables_at_frame f before _ _ _ _ Exit Ft)End Time)as WLast.
change(memory(state_frame fin)cell=memory(state_frame z)cell);rewrite Last,<-Entry;change(memory last cell=memory en cell);rewrite WLast.
change(memory(state_frame before)cell=memory en cell);rewrite Exit;exact Marked.
Qed.

Import SourceSemantics.
Import Qz437 Qzd19 Qzd0d Qzaea Qz22 Qz9e3.
Local Opaque guestAst guest_table.
Theorem initialized_withdrawal_optional_window input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bo ->w2n(w_log w)<=w2n cell ->
(forall en,reached opt s (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo) ->

FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Log Gaps Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OutputTop & ArrayTop & _ & _ & _ & ReadTop & _).
apply(withdrawal_optional_from_block_mark s t bo arr idx w addr cell rv Ms W Lo Hi Key);
[change(w2n sponge_frontier)with 2701132496 in Front;lia|lia| | |exact Run].
{ intros en f r Site Tables Addr Record.
destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(state_frame f)cell=memory en cell);rewrite(direct_return_frame _ _ _ _ Done).
exact(withdrawal_block_mark_word en marked bo arr idx w keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ Ms Site) Tables Lo Hi Addr eq_refl SetIt (Gaps en Site Tables) Log Before). }
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) opt s after_block_read en (proj1 Ms) ltac:(vm_compute;reflexivity) Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(witness_word_kept en last cell v (path_code _ _ (proj1 M) _ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia) Ne Below Front U P End ltac:(lia)) End).
Qed.
End Qz1483.

Module Qz1484.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz147e Qz146e.
Import Qz1483.
Theorem withdrawal_optional_earlier_word {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before Witness Run.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Top & Rd & _).
apply(withdrawal_optional_from_block_mark s t bo arr idx w addr cell rv M W Lo Hi A);
[change sourceBase with 2701131776 in Base;lia|lia| |exact Witness|exact Run].
intros en f r Site Tables Addr Record.
destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(state_frame f)cell=memory en cell);rewrite(direct_return_frame _ _ _ _ Done).
exact(withdrawal_read_mark_older_word en marked bo arr idx w BlockRead keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ M Site) Tables Lo Hi Addr eq_refl SetIt ltac:(discriminate) Base Before).
Qed.
Import SourceSemantics.
Import Qz437 Qzd19 Qzd0d Qzaea Qz22 Qz9e3.
Local Opaque guestAst guest_table.
Theorem initialized_withdrawal_optional_word input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(withdrawal_optional_earlier_word s t bo arr idx w addr cell rv Ms W Lo Hi Key);[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Front;lia|exact Before| |exact Run].
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) opt s after_block_read en (proj1 Ms) ltac:(vm_compute;reflexivity) Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(witness_word_kept en last cell v (path_code _ _ (proj1 M) _ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia) Ne Below Front U P End ltac:(lia)) End).
Qed.
End Qz1484.

Module Qz1485.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qz1484.
Theorem output_withdrawal_account_at_window input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(w2n cell+8<=w2n bo \/w2n cell+8<=w2n(w_bs w)) ->
(forall en z val,reached output_init out (function_body guestFn_get_account_optional)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return val),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time Upper Optional.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_optional input ctxt s0 k out en z bo arr idx w addr lower v D Out Here (tables_at_frame s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Word:memory z cell=memory en cell).
{ apply(Optional en z v Here eq_refl (tables_at_frame s en _ _ _ _ eq_refl W) eq_refl Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
change(memory(state_frame t)cell=memory s cell);rewrite Exit,(direct_return_frame _ _ _ _ End);change(memory mid cell=memory en cell);rewrite <-Word;change(memory mid cell=memory b cell).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|reflexivity].
pose proof B as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
apply(empty_sender_call_frame b mid hp (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Next)) H Limit Call);destruct Upper;lia.
Qed.
End Qz1485.

Module Qz1486.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qz1484.
Import Qz1485.
Theorem output_withdrawal_account_word input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Time Front Before Nib Below.
apply(output_withdrawal_account_at_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Time (or_intror Before)).
intros en z val Here Same Tables Key Get Cut.
apply(initialized_withdrawal_optional_word input ctxt s0 k en z bo arr idx w addr cell nib val lower D
(reached_trans _ _ _ _ _ _ Out Here) Tables Lo Hi Key Front Before);try assumption.
now rewrite Same.
Qed.
End Qz1486.

Module Qz1487.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437 Qz684.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qzdb Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qz147e.
Theorem withdrawal_jset_older_word {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M State Dest Lo Bound T K V Run Base Before Journal.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(withdrawal_set_before_block en fin bo arr idx w dest key val rv cell (path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call Base Before)as Out.
change(memory(state_frame t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell);rewrite Out.
pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;apply Write;lia.
Qed.
Import Qza12 Qzde4 Qzde3 Qz8c Qz7f Qzdb.
Lemma withdraw_write_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Base Before Journal;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);exact(withdrawal_jset_older_word en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before Journal).
Qed.
Lemma set_account_earlier_word {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
change(memory(state_frame t)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End);exact(withdraw_write_word s u bo arr idx w (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val cell M W Lo Hi A V Call Base Before Journal).
Qed.
Lemma set_account_call_word {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(set_account_earlier_word en fin bo arr idx w addr val rv cell Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E Base Before Journal).
Qed.
End Qz1487.

Module Qz1488.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qz1477 Qz1487.
Import Qz1480.
Definition withdrawal_write_window w (bo cell:word 64):=
(sourceBase<=w2n cell /\w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n(w_log w)+journal_bytes<=w2n cell /\w2n cell+8<=w2n bo).
Lemma set_account_window {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->
withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M W Low Bound Arg Value Run [(L & B & J)|(L & B)].
- exact(set_account_call_word s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B J).
- exact(set_account_call_descriptor_word s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B).
Qed.
Lemma withdrawal_destroy_window {F}(s t:state 64 F)bo arr idx w addr ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A Run Window.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(tables_at_frame fin u _ _ _ _ Exit(withdraw_empty_destroy en fin bo arr idx w v Me(tables_at_frame s en _ _ _ _ Entry S)E))as U.
pose proof(destroy_storage_empty_frame en fin v Me(withdrawal_tables_empty _ _ _ _ _ (tables_at_frame s en _ _ _ _ Entry S))E)as Data;injection Data as Mem _.
assert(C:memory u cell=memory s cell)by(change(memory(state_frame u)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(f_equal(fun m=>m cell)Mem)).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
rewrite <-C;change(memory(state_frame t)cell=memory u cell);rewrite(direct_return_frame _ _ _ _ End);exact(set_account_window u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) cell (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt Window).
Qed.
Theorem withdrawal_commit_window {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A V Run Window;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(set_account_window s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a"))cell M S Lo Hi A V Write Window)as Word.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(memory(state_frame last)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End),<-Word.
assert(Bword:memory b cell=memory u cell)by(change(memory mid cell=memory u cell);exact(f_equal(fun m=>m cell)Mem)).
rewrite <-Bword;change(memory z cell=memory b cell).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|reflexivity].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
change(memory(state_frame z)cell=memory(state_frame b)cell);rewrite Exit,<-Entry;exact(withdrawal_destroy_window en fin bo arr idx w addr v0 cell Me(tables_at_frame b en _ _ _ _ Entry Up)Lo Hi Addr E Window).
Qed.
End Qz1488.

Module Qz1489.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz1486 Qz1488.
Theorem output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->withdrawal_write_window w bo cell ->
(forall en z ret,reached output_init out (function_body guestFn_get_account)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Before Window Getter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_account input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter (tables_at_frame s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
assert(Wz:memory z cell=memory s cell).
{ apply(Getter _ z ret Enter eq_refl (tables_at_frame s _ _ _ _ _ eq_refl Input) eq_refl Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(copied_account_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:deposit_heap_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(tables_across_journal_frame b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x OldBound _;exact(Old x OldBound). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
assert(Bhp:w2n cell+8<=w2n hp).
{ pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & Gap0 & Fit0 & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;lia. }
pose proof(proj2 Fm cell Bhp)as Wmid.
change(memory(state_frame t)cell=memory s cell);rewrite End,Finish,(direct_return_frame _ _ _ _ R),Exit.
change(memory f cell=memory s cell);rewrite <-Wz.
change(memory f cell=memory b cell);rewrite <-Wmid.
change(memory f cell=memory(state_frame mid)cell);rewrite <-Entry.
exact(withdrawal_commit_window en f bo arr idx w addr hp v cell Me(tables_at_frame mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev Window).
Qed.
End Qz1489.

Module Qz148a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz1486.
Import Qz1489 Qz1488.
Theorem output_withdrawal_credit_word input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Front Before Journal Nib Below.
apply(output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site Input Order Lo HiKey Akey U P Run Cut ltac:(lia)).
- left;split;[|exact(conj Before Journal)].
change(w2n sponge_frontier)with 2701132496 in Front;change sourceBase with 2701131776;lia.
- intros en z ret Enter Name Tables Addr Look Time.
apply(output_withdrawal_account_word input ctxt s0 k out en z bo arr idx w addr cell nib lower ret D Out Enter Tables Order Lo HiKey Addr U P Look Time);try assumption.
now rewrite Name.
Qed.
End Qz148a.

Module Qz148b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz1486 Qz1488.
Import Qz1489 Qz1485 Qz1483 Qz1482.
Theorem withdrawal_credit_from_block_mark input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->
w2n(w_log w)+journal_bytes<=w2n cell ->w2n sponge_frontier<=w2n cell ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
(forall en,reached output_init out (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Cut End Log Front Nib Below Gaps.
apply(output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Cut End (or_intror(conj Log End))).
intros getter z ret Here Same Tables Key Get Time.
apply(output_withdrawal_account_at_window input ctxt s0 k out getter z bo arr idx w addr cell lower ret D Out Here Tables Order Lo Hi Key U P Get Time (or_introl End)).
intros en fin value At Ge Te Ae Read Tfin.
apply(initialized_withdrawal_optional_window input ctxt s0 k en fin bo arr idx w addr cell nib value lower D
(reached_trans _ _ _ _ _ _ Out At) Te Lo Hi Ae Front End ltac:(lia));try assumption.
- intros x Visit Wx;exact(Gaps x (reached_trans _ _ _ _ _ _ At Visit) Wx).
- now rewrite Ge,Same.
Qed.
End Qz148b.

Module Qz148c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz9b4 Qz1479 Qz3d Qz7f9 Qz7f Qz191.
Import alist.
Import Qz148a Qz147b.
Import Qz148b Qz1482.
Definition withdrawal_observed_cell {F}(out:state 64 F)bo arr idx w (cell:word 64):=
(w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n cell+8<=w2n bo /\w2n(w_log w)+journal_bytes<=w2n cell /\
forall en,reached output_init out (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo).
Theorem actual_row_credit_word_observed input ctxt s0 k out s t bo arr idx w rows j count lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time Front Window Nib Below.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(returned_discard_has_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(memory z cell=memory en cell);destruct Window as[(Before & Journal)|(EndCell & Log & Gaps)].
- exact(output_withdrawal_credit_word input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time Front Before Journal Nib Below).
- exact(withdrawal_credit_from_block_mark input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time EndCell Log Front Nib Below Gaps).
Qed.

Import Qz147a Qz147b Qz359 Qz1b Qz31.
Import Qz147c.
Theorem withdrawal_iteration_word_observed input ctxt s0 k out s t bo arr idx w rows j n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time Front Window Nib Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w b en Mem G Dom Byte (tables_at_frame s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite G;exact Nib).
pose proof(actual_row_credit_word_observed input ctxt s0 k out en mid bo arr idx w rows j n lower cell nib D Out At We Order Lo Span Live R U P Credit Cut Front Window Ne Below)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
assert(Cm:memory after=memory mid).
{ rewrite evaluate_eqn in Clear;cbn[evaluate_body eval]in Clear;destruct(is_valid_value _ _ _ _)in Clear;[injection Clear as <-;reflexivity|discriminate Clear]. }
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
lazymatch type of Exit with state_frame ?x=_=>change(memory(state_frame x)cell=memory s cell)end;rewrite Exit,F;change(memory after cell=memory b cell);rewrite Cm,Mid,Mem;reflexivity.
Qed.

Import Qz147c Qz465.
Import Qzaea.
Theorem withdrawal_loop_earlier_word_observed input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->w2n nib+64<=w2n cell ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Window Below s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time Nib;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;reflexivity].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_tables input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower D Out Here (tables_at_frame s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
pose proof(withdrawal_iteration_word_observed input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower cell nib D Out Here (tables_at_frame s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia) Front Window Nib Below)as Keep.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code(dec_clock s)=guest_table)by(exact(path_code _ _ C0 _ _ (reached_trans _ _ _ _ _ _ Out Here))).
assert(Nm:FLOOKUP(globals mid)nibble_key=Some(ValWord nib))by(rewrite(run_keeps_key _ _ (proj1 nibble_key_checked)(withdrawal_iteration,dec_clock s) C eq_refl _ _ Body);exact Nib).
change(memory mid cell=memory s cell)in Keep;rewrite <-Keep;exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time Nm).
Qed.
End Qz148c.

Module Qz148d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz9b4 Qz1479 Qz3d Qz7f9 Qz7f Qz191.
Import alist.
Import Qz147a Qz147b Qz359 Qz1b Qz31.
Import Qz147c.
Import Qz465 Qz49 Qz147d Qzdd5 Qzcff Qz9c4.
Import Qzd46.
Definition withdrawal_inputs {F} := @Qzd46.withdrawal_inputs F.
Definition withdrawal_merge:=withdraw_call(strlit "incorporate_tx_into_block")[].
Lemma returning_input_decl {F} root(start s t:state 64 F)key sh e q ret:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->
exists v z,eval s e=Some v /\reached root start q(set_var key v s) /\evaluate(q,set_var key v s)=(Some(panSem.Return ret),z) /\t=leave_local s z key.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & z & V & _ & A & E).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x & y & X & Y & ->);rewrite V in X;injection X as <-;rewrite E in Y;injection Y as <-;exists v,z;auto.
Qed.
Lemma withdrawal_field_read {F}(s:state 64 F)pl off value v:has_word s(strlit "pl")pl ->gas_cell s pl off=panSem.Word value ->
eval s(panLang.Load One(Op asm.Add[Var Local(strlit "pl");Const(n2w off)]))=Some v ->v=ValWord value.
Proof.
intros P W;cbn[eval extra.OPT_MMAP];rewrite P;change(mem_load One(pl+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v ->v=ValWord value).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _);[unfold gas_cell in W;rewrite W;intros [= <-];reflexivity|discriminate].
Qed.
Import Qz148c Qzaea.
End Qz148d.

Module Qz148e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzde6 Qz146e Qz146f Qz29d Qz22.
Local Opaque guestAst guest_table.
Import Qz1470 Qz1471 Qzae9 Qzc2c.
Import Qzddc Qza18 Qz15f Qz159 Qz3c Qz2a0 Qz17e Qz93 Qz14f Qz684.

Import Qz2a0 Qz15f Qz4b.
Import Qz109a Qza12 Qzc2c Qz50 Qz464 Qzddd Qzd55 Qz1472 Qz1475 Qz63 Qz7e Qz4be Qzd24.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1476 Qz1477 Qz1478 Qz4d.
Import Qz9b4 Qz1479 Qz3d Qz7f9 Qz7f Qz191.
Import alist.
Import Qz147a Qz147b Qz359 Qz1b Qz31.
Import Qz147c.
Import Qz465 Qz49 Qz147d Qzdd5 Qzcff Qz9c4.
Import Qzd46.
Import Qz148d.
Definition withdrawal_inputs {F} := @Qz148d.withdrawal_inputs F.
Definition withdrawal_merge:=Qz148d.withdrawal_merge.
Definition returning_input_decl {F} := @Qz148d.returning_input_decl F.
Definition withdrawal_field_read {F} := @Qz148d.withdrawal_field_read F.
End Qz148e.

Module Qz148f.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz2b8 Qz2b7 Qz39b Qz46b Qz5ed Qz5f6 Qz5f5 Qz8c Qze5 Qz1a3.

Import Qz5f7 Qz659.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qz2f4.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Import Qz9dc Qz146d Qz143e Qz143d Qzd74 Qz146c Qz146b Qz146a Qz49 Qz2a0 Qz1437 Qz1a3 Qz1d Qz183 Qz2f5 Qzb06.
Definition withdrawal_account_changes:=map strlit ["idx_start_account";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition account_scan_writer f:=listed_builder_call builder_readers f ||listed_builder_call withdrawal_account_changes f.






Import Qz148e Qz465 Qz6b0 Qz889 Qz9e5 Qz2ff.
End Qz148f.

Module Qz1490.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Qz942 Qz2f4 Qz654 Qz320 Qz31f Qz7e Qz19d Qz3 Qz5 Qz653 Qz1 Qz5f7 Qz148f Qz145e Qz1460 Qz5f9 Qz5da.
Definition vector_names:=map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition vector_bodies:=map function_body [guestFn_add_balance_change;guestFn_add_nonce_change;guestFn_add_code_change;guestFn_bal_remove_change].
Definition vector_family:=Eval vm_compute in call_closure 5000 [] vector_names.
Definition vector_member(f:funname):=existsb(fun g=>bool_decide(g=f))vector_family.
Definition not_accounts_set(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(match args with Var Global k::_=>bool_decide(k=strlit "bal_accounts")|_=>false end)
|_=>false end.
Definition delete_start(p:prog 64):=match p with
|Dec k _ _(Dec t _ _(DecCall l _ f _ (Seq(If _ _ _) _)))=>
bool_decide(k=strlit "klen") && bool_decide(t=strlit "stride") && bool_decide(l=strlit "leaf") && bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Definition vector_start(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "bal_ensure_account") || bool_decide(f=strlit "htab_get")
|_=>false end.
Example vector_calls_checked:
forallb(excluded_entry not_accounts_set vector_member)(functions guestAst)=true /\
forallb(excluded_entry delete_start vector_member)(functions guestAst)=true /\
forallb(excluded_entry vector_start Qz5da.writer_family)(functions guestAst)=true /\
delete_start(function_body guestFn_htab_del)=true /\
forallb(fun p=>excludes_site not_accounts_set vector_member p &&excludes_site delete_start vector_member p &&
vector_start p &&output_tail_floor_check p &&negb(setter_header p))vector_bodies=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma skip_index_vector:~List.In(strlit "idx_start_account")builder_vector_changes.
Proof. intros [E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Lemma skip_code_vector:~List.In(strlit "get_code")builder_vector_changes.
Proof. intros [E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Local Opaque functions guestAst guest_table.
Lemma account_vector_body f(vs:list(panSem.v 64))p ls rt:List.In f withdrawal_account_changes ->List.In f builder_vector_changes ->
lookup_code guest_table f vs=Some(p,(ls,rt)) ->List.In p vector_bodies.
Proof.
intros Name V Look;destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(False_rect _ (skip_index_vector V)).
- exact(False_rect _ (skip_code_vector V)).
- lookup_merge_table_body Look (function_body guestFn_add_balance_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_add_nonce_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_add_code_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_bal_remove_change);cbn[vector_bodies List.map List.In];tauto.
Qed.
Lemma vector_body_facts p:List.In p vector_bodies ->
excludes_site not_accounts_set vector_member p=true /\excludes_site delete_start vector_member p=true /\
vector_start p=true /\output_tail_floor_check p=true /\setter_header p=false.
Proof.
intros I;destruct vector_calls_checked as(_ & _ & _ & _ & All);rewrite forallb_forall in All;specialize(All _ I).
repeat rewrite Bool.andb_true_iff in All;destruct All as((((A & B) & C) & D) & E);apply Bool.negb_true_iff in E;tauto.
Qed.

Lemma vector_no_delete {F} p(s u:state 64 F):
List.In p vector_bodies ->code s=guest_table ->~reached p s (function_body guestFn_htab_del)u.
Proof.
intros P C At;destruct vector_calls_checked as(_ & Safe & _ & Yes & _).
destruct(vector_body_facts p P)as(_ & Check & _).
pose proof(excluded_reach _ _ Safe p s _ u C Check At);congruence.
Qed.
End Qz1490.

Module Qz1491.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz5ed Qz1.
Import words.
Import asm.
Import Qz65d Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition union_header(p:prog 64):=match p with
|Dec k One (panLang.Load One (Op asm.Add [Var Local src;panLang.Const off])) (Dec i One _ (Seq(While _ _) _)) =>
bool_decide(k=strlit "cap" /\src=strlit "src" /\off=n2w 24 /\i=strlit "i")
|_=>false end.
Definition named_union f:=bool_decide(f=strlit "htab_union_into").


Local Opaque guest_table evaluate guestAst.
End Qz1491.

Module Qz1492.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz5ed Qz1.
Import words.
Import asm.
Import Qz65d Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1491 Qz654.
Import Qz50 Qz196.
Import list.
Import Qz660 Qz5f7 Qz431.
Import Qz1438 Qz1437 Qz1227 Qz9fd Qz183 Qz162 Qzd6c Qz1 Qzdb Qz1d Qz17 Qz4b Qz2ff.
Import Qz143e Qzd74 Qz39b.
Import Qz143f.
Definition pinned_destination_layout {F}(en:state 64 F) ts cell pins dst:=
exists (hp:word 64) r,table_address r=dst /\heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\
forall a,pinned_word ts cell pins a ->separated_row_word hp r a.


Lemma pinned_set_frame {F}(en z:state 64 F)ts cell pins dst key value ret:
mapped en ->pinned_destination_layout en ts cell pins dst ->
has_word en(strlit "t")dst ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(setter,en)=(Some(panSem.Return ret),z) ->forall a,pinned_word ts cell pins a ->memory z a=memory en a.
Proof.
intros M (hp & r & <- & H & Fit & Ready & Sep) T K V Run a Own.
exact(separated_row_set_word en z hp r key value ret a Ready H Fit M T K V Run (Sep a Own)).
Qed.
End Qz1492.

Module Qz1493.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz5ed Qz1.
Import words.
Import asm.
Import Qz65d Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1491 Qz654.
Import Qz50 Qz196.
Import list.
Import Qz660 Qz5f7 Qz431.
Import Qz1438 Qz1437 Qz1227 Qz9fd Qz183 Qz162 Qzd6c Qz1 Qzdb Qz1d Qz17 Qz4b Qz2ff.
Import Qz143e Qzd74 Qz39b.
Import Qz143f.
Import Qz1492 Qzdea Qz9f7 Qz46 Qz67b.
Lemma pinned_layout_from_group {F}(en:state 64 F)hp owns rows target ts cell pins:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->reusable_instance_group en hp owns rows ->List.In target rows ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns ts 72 ->(exists b n,owns b n /\contained_word b n cell) ->
(forall off tab,List.In(off,tab)pins ->off+8<=72 /\tab<>table_address target /\
exists peer,List.In peer rows /\table_address peer=tab) ->
pinned_destination_layout en ts cell pins(table_address target).
Proof.
intros Hp Fit (Ready & Apart) Member Bounds Tx (base & bytes & Prior & InCell) Pins.
destruct(Ready target Member)as(Live & Frame);exists hp,target;split;[reflexivity|split;[exact Hp|split;[exact Fit|split;[exact Live|]]]].
intros addr [->|[->|(off & tab & Pin & [->| ->])]].
- exists base,bytes;destruct(Bounds _ _ Prior)as(L & Size & Top);split;[exact L|split;[exact Size|split;[exact Top|split;[apply(proj1(apart_as_segments _ _) Frame);exact Prior|exact InCell]]]].
- destruct(Bounds _ _ Tx)as(L & Size & Top);exact(owned_row_slot hp target owns ts 72 16 Frame Tx L Size Top ltac:(lia)).
- destruct(Bounds _ _ Tx)as(L & Size & Top);destruct(Pins _ _ Pin)as(Slot & _);exact(owned_row_slot hp target owns ts 72 off Frame Tx L Size Top Slot).
- destruct(Pins _ _ Pin)as(_ & Ne & peer & In & <-).
pose proof(proj1(Ready peer In))as(L & Width & Wide & Content).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide _ _ Head)as(Base & Size & Top).
exact(owned_row_slot hp target (instance_segments peer)(table_address peer)88 24
(Apart target peer Member In ltac:(congruence)) Head Base Size Top ltac:(lia)).
Qed.
End Qz1493.

Module Qz1494.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz5ed Qz1.
Import words.
Import asm.
Import Qz65d Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1491 Qz654.
Import Qz50 Qz196.
Import list.
Import Qz660 Qz5f7 Qz431.
Import Qz1438 Qz1437 Qz1227 Qz9fd Qz183 Qz162 Qzd6c Qz1 Qzdb Qz1d Qz17 Qz4b Qz2ff.
Import Qz143e Qzd74 Qz39b.
Import Qz143f Qz1440.
Import Qz1492 Qzdea Qz9f7 Qz46 Qz67b.
Import Qz1493 Qzd66 Qzc30 Qz889 Qz6b0 Qz6b5.
Definition record_pointer {F}(en:state 64 F)base off:word 64:=
match gas_cell en base off with Word ptr=>ptr end.
Lemma bound_row_addresses {F}(en:state 64 F)base specs items:
List.Forall2(represents_block_row en base)specs items ->
map (record_pointer en base)(map record_offset specs)=map table_address items.
Proof.
intros Rows;induction Rows as[|spec item rest more ((Dom & Slot) & Width & Stride) Bind IH];[reflexivity|].
cbn[map];unfold record_pointer at 1;rewrite Slot,IH;reflexivity.
Qed.
Lemma distinct_mapped_members {A B:Type}(f:A->B)xs x y:List.NoDup(map f xs) ->List.In x xs ->List.In y xs ->
f x=f y ->x=y.
Proof.
induction xs as[|h tl IH];cbn;[tauto|].
intros ND X Y E;inversion ND as[|? ? Fresh Rest];subst.
destruct X as[<-|X],Y as[<-|Y];auto.
- exfalso;apply Fresh;rewrite E;apply in_map;exact Y.
- exfalso;apply Fresh;rewrite <-E;apply in_map;exact X.
Qed.
Definition code_peer_rows (pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off [24;32;48].

Lemma withdrawal_code_peer_rows pins:
map fst pins=[24;32;48] ->code_peer_rows pins.
Proof.
intros Offsets off tab Present;rewrite <-Offsets;exact(in_map fst pins (off,tab) Present).
Qed.

Lemma code_peer_transaction_rows pins:code_peer_rows pins ->pinned_transaction_rows pins.
Proof.
intros Peers off tab Present.
destruct(Peers off tab Present)as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma pinned_bound_tx_code_peers {F}(en:state 64 F)tx pins fresh:
List.Forall2(represents_block_row en tx)tx_rows fresh ->List.NoDup(map table_address fresh) ->
code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall off tab,List.In(off,tab)pins ->
off+8<=72 /\tab<>record_pointer en tx 40 /\exists peer,List.In peer fresh /\table_address peer=tab.
Proof.
intros Bind ND Offsets Slots off tab In.
pose proof(bound_row_addresses en tx _ _ Bind)as Rows.
pose proof(Offsets off tab In)as O.
assert(Here:List.In off(map record_offset tx_rows))by(destruct O as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Val:record_pointer en tx off=tab)by(unfold record_pointer;now rewrite(Slots _ _ In)).
split;[destruct O as[<-|[<-|[<-|[]]]];lia|split].
- intros Same;rewrite <-Rows in ND.
assert(E:off=40)by(apply(distinct_mapped_members (record_pointer en tx) (map record_offset tx_rows) off 40 ND Here ltac:(vm_compute;tauto));congruence).
destruct O as[<-|[<-|[<-|[]]]];discriminate E.
- assert(Mem:List.In tab(map table_address fresh))by(rewrite <-Rows,<-Val;apply in_map;exact Here).
apply in_map_iff in Mem as(peer & Eq & Peer);exists peer;auto.
Qed.
End Qz1494.

Module Qz1495.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz5ed Qz1.
Import words.
Import asm.
Import Qz65d Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1491 Qz654.
Import Qz50 Qz196.
Import list.
Import Qz660 Qz5f7 Qz431.
Import Qz1438 Qz1437 Qz1227 Qz9fd Qz183 Qz162 Qzd6c Qz1 Qzdb Qz1d Qz17 Qz4b Qz2ff.
Import Qz143e Qzd74 Qz39b.
Import Qz143f.
Import Qz1492 Qzdea Qz9f7 Qz46 Qz67b.
Import Qz1493 Qzd66 Qzc30 Qz889 Qz6b0 Qz6b5.
Import Qz1494 Qzd6a Qzd64 Qzd63 Qz993 Qzd61.
Lemma distinct_app_members {A:Type}(xs ys:list A):List.NoDup(xs++ys) ->
List.NoDup ys /\(forall x,List.In x xs -> ~List.In x ys).
Proof.
induction xs as[|h tl IH];cbn;intros ND;[split;[exact ND|tauto]|].
inversion ND as[|? ? None Rest];subst;destruct(IH Rest)as(End & Disjoint).
split;[exact End|intros x [<-|In] Right;[apply None;apply in_or_app;auto|exact(Disjoint x In Right)]].
Qed.
Lemma pinned_group_destination_for_code_peers {F}(en:state 64 F)hp owns old fresh tx cell pins tab:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->reusable_instance_group en hp owns(old++fresh) ->
List.NoDup(map table_address(old++fresh)) ->List.Forall2(represents_block_row en tx)tx_rows fresh ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns tx 72 ->(exists b n,owns b n /\contained_word b n cell) ->
code_peer_rows pins ->(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
(List.In tab(map table_address old) \/ tab=record_pointer en tx 40) ->
pinned_destination_layout en tx cell pins tab.
Proof.
intros Hp Fit G ND Rows Bounds Tx Prior Offsets Slots Dest.
rewrite map_app in ND;destruct(distinct_app_members _ _ ND)as(Fresh & Cross).
pose proof(pinned_bound_tx_code_peers en tx pins fresh Rows Fresh Offsets Slots)as P.
assert(Bind:tab=record_pointer en tx 40 ->List.In tab(map table_address fresh)).
{ intros ->;rewrite <-(bound_row_addresses en tx _ _ Rows);apply in_map;vm_compute;tauto. }
assert(Any:List.In tab(map table_address(old++fresh))).
{ rewrite map_app;apply in_or_app;destruct Dest as[D|D];[left;exact D|right;exact(Bind D)]. }
apply in_map_iff in Any as(target & E & Mem);rewrite <-E.
refine(pinned_layout_from_group en hp owns _ target tx cell pins Hp Fit G Mem Bounds Tx Prior _).
intros off p Pin;destruct(P off p Pin)as(Size & Ne & peer & In & Ptr).
split;[exact Size|split;[|exists peer;split;[apply in_or_app;auto|exact Ptr]]].
intros Same;destruct Dest as[OldPtr|Code];[|congruence].
apply(Cross tab OldPtr);rewrite <-E,<-Same,<-Ptr;apply in_map;exact In.
Qed.
End Qz1495.

Module Qz1496.
Import Qzd62.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz653.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz5ed Qz1.
Import words.
Import asm.
Import Qz65d Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1491 Qz654.
Import Qz50 Qz196.
Import list.
Import Qz660 Qz5f7 Qz431.
Import Qz1438 Qz1437 Qz1227 Qz9fd Qz183 Qz162 Qzd6c Qz1 Qzdb Qz1d Qz17 Qz4b Qz2ff.
Import Qz143e Qzd74 Qz39b.
Import Qz143f.
Import Qz1492 Qzdea Qz9f7 Qz46 Qz67b.
Import Qz1493 Qzd66 Qzc30 Qz889 Qz6b0 Qz6b5.
Import Qz1494 Qzd6a Qzd64 Qzd63 Qz993 Qzd61.
Import Qz1495.
Definition withdrawal_group {F}(en:state 64 F)bs tx cell:=
exists hp owns old fresh,heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_group en hp owns(old++fresh) /\
List.NoDup(map table_address(old++fresh)) /\List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row en tx)tx_rows fresh /\(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
owns bs 80 /\owns tx 72 /\(exists b n,owns b n /\contained_word b n cell).
Theorem withdrawal_group_seed {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->
withdrawal_group en bs tx cell.
Proof.
intros(hp & old & fresh & H & _ & Hi & Order & _ & _ & _ & B & T & Unique & Gr & Bounds) Low High.
exists hp, (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx),old,fresh.
split;[exact H|split;[exact Hi|split;[apply seed_runtime_group;exact Gr|split;[exact Unique|split;[exact B|split;[exact T|split;[exact Bounds|split;[|split]]]]]]]].
- left;left;auto.
- right;auto.
- exists(n2w 88),(w2n bs+80-88);split;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem withdrawal_group_field_for_code_peers {F}(en:state 64 F)bs tx cell pins tab:
withdrawal_group en bs tx cell ->code_peer_rows pins ->
(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
((exists off,List.In off(map record_offset block_rows) /\gas_cell en bs off=Word tab) \/gas_cell en tx 40=Word tab) ->
pinned_destination_layout en tx cell pins tab.
Proof.
intros(hp & owns & old & fresh & H & Fit & Group & ND & B & T & Bounds & Bs & Tx & Cell) Offsets Slots D.
apply(pinned_group_destination_for_code_peers en hp owns old fresh tx cell pins tab H Fit Group ND T Bounds Tx Cell Offsets Slots).
destruct D as[(off & In & Field)|Field].
- left;rewrite <-(bound_row_addresses en bs _ _ B).
assert(Ptr:record_pointer en bs off=tab)by(unfold record_pointer;now rewrite Field).
rewrite <-Ptr;apply in_map;rewrite map_app;apply in_or_app;auto.
- right;unfold record_pointer;now rewrite Field.
Qed.
End Qz1496.

Module Qz1497.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz993 Qz2a0 Qz1 Qz46 Qz17 Qz6b0 Qz9fd Qzdb Qz50 Qz6af Qz889 Qz9f7 Qzd66 Qz1494 Qzd6a Qz9ec Qz1496 Qz143f Qz1492.
Open Scope N_scope.
Lemma mark_code_frame_for_peers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder cell pins:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Low High Offsets Bind addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Slots:forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab).
{ intros off tab In;change(gas_cell(state_frame en)tx off=Word tab);rewrite Entry;exact(Bind off tab In). }
pose proof(withdrawal_group_seed en bs pl rows n bo arr tx log builder cell Ge Low High)as Group.
pose proof(withdrawal_group_field_for_code_peers en bs tx cell pins (table_address item) Group Offsets Slots (or_intror Se))as Layout.
intros a Read;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(pinned_set_frame en fin tx cell pins _ addr (n2w 1) rv Me Layout T K V Body a Read).
Qed.
End Qz1497.

Module Qz1498.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qzc2d Qz6b0 Qz9fd Qz39b Qzc30 Qz9f7 Qz6af Qzd66.
Import lemmas.
Lemma tx_member_scratch_words {F}(en:state 64 F)bs pl rows n bo arr tx log builder (scratch:word 64) off tab hp:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->List.In off(map record_offset tx_rows) ->off+8<=72 ->
gas_cell en tx off=Word tab ->
forall a,a=(tx+n2w off)%w \/a=(tab+n2w 24)%w ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns (h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr0 (b & len & Buf & Lo & E) High Row Off Slot a Sel.
unfold heap_ptr_at in H;rewrite Ptr0 in H;injection H as <-;destruct Sel as[->| ->].
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply in_map_iff in Row as(spec & <- & In).
destruct(row_binding_member en tx _ _ spec T In)as(pre & peer & post & Eq & (_ & Field) & Size & Stride).
rewrite Slot in Field;injection Field as Ptr.
assert(Member:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer Member)as(Ready & Apart).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
destruct(instance_span en hp peer _ _ Ready Head)as(Start & End).
destruct(Apart b len _ _ Buf Head)as[Left|Right].
all:rewrite <-Ptr in *;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1498.

Module Qz1499.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Import Qz1440.
Open Scope N_scope.
Import Qzc2d Qz6b0 Qz9fd Qz39b Qzc30 Qz9f7 Qz6af Qzd66.
Import lemmas.
Import Qz143f Qz1498.
Lemma pinned_scratch_geometry_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder (scratch:word 64)hp cell pins:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->w2n cell+8<=w2n scratch ->pinned_transaction_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall a,pinned_word tx cell pins a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns Gr H Buf Below Old Offsets Slots a [->|[->|(off & tab & Pin & Sel)]].
- destruct Buf as(b & len & O & L & R);destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-;lia.
- destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _);unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Offsets off tab Pin)as Row.
exact(tx_member_scratch_words en bs pl rows n bo arr tx log builder scratch off tab hp Gr H Buf Below Row
(transaction_offset_room off Row) (Slots off tab Pin) a Sel).
Qed.
End Qz1499.

Module Qz149a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Import Qzc2d Qz6b0 Qz9fd Qz39b Qzc30 Qz9f7 Qz6af Qzd66.
Import lemmas.
Import Qz143f Qz1498.
Import Qz1440 Qz1499 Qzdf9 Qz9ec.
Lemma pinned_code_buffer_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:
let buf:=block_key_address bs in active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
forall a,pinned_word tx cell pins a ->w2n a+8<=w2n buf \/w2n buf+52<=w2n a.
Proof.
intros buf Gr Low High Before Offsets Slots a Pin;pose proof Gr as(hp & old & fresh & Ptr & Rest).
destruct(pinned_scratch_geometry_for_rows en bs pl rows n bo arr tx log builder buf hp cell pins Gr Ptr
(ex_intro _ buf(ex_intro _ 64(conj(active_key_region bs pl rows n bo arr tx log builder)(conj(N.le_refl _)(N.le_refl _)))))
High ltac:(lia) Offsets Slots a Pin)as(_ & Away);lia.
Qed.
End Qz149a.

Module Qz149b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz993 Qz2a0 Qz1 Qzdb Qz17 Qzd6a Qze70 Qzdf9 Qz9ec Qz143f Qz1494 Qz1497 Qz149a Qz464 Qzcfd Qz2ff Qz51 Qzcfe Qz63 Qz196 Qz4d0 Qz1a2 Qze6e Qz17e Qz159.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem active_code_preserves_pins {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Lc Hc Offsets Slots Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- intros a _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
assert(BeforeWords:forall a,pinned_word tx cell pins a ->memory z a=memory s a).
{ intros a Pin;rewrite <-(f_equal fst Before:memory en=memory s);apply Around.
exact(pinned_code_buffer_for_rows s bs pl rows n bo arr tx log builder cell pins G Lo Floor Hc (code_peer_transaction_rows pins Offsets) Slots a Pin). }
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
assert(SlotsU:forall off tab,List.In(off,tab)pins ->gas_cell u tx off=Word tab).
{ intros off tab I;unfold gas_cell;change(memory z (tx+n2w off)%w=Word tab);rewrite BeforeWords;[exact(Slots off tab I)|right;right;exists off,tab;auto]. }
pose proof(mark_code_frame_for_peers u mid bs pl rows n bo arr tx log builder cell pins Mu Gz0 Lc Hc Offsets SlotsU ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as W.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
intros a Pin;rewrite(f_equal fst All:memory t=memory mid),(W a Pin);exact(BeforeWords a Pin).
Qed.

Theorem active_withdrawal_code_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Key Lo High C Before Offsets Slots Run.
exact(active_code_preserves_pins s t bs pl rows n bo arr tx log builder cell pins ret M G Key Lo High C Before (withdrawal_code_peer_rows pins Offsets) Slots Run).
Qed.
End Qz149b.

Module Qz149c.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz2b8 Qz2b7 Qz39b Qz46b Qz5ed Qz5f6 Qz5f5 Qz8c Qze5 Qz1a3.

Import Qz5f7 Qz659.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qz2f4.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Import Qz9dc Qz146d Qz143e Qz143d Qzd74 Qz146c Qz146b Qz146a Qz49 Qz2a0 Qz1437 Qz1a3 Qz1d Qz183 Qz2f5 Qzb06.
Import Qz148f Qz143f Qz1c8.
Import Qz1467 Qz1460 Qz17 Qz2ff.
Definition pinned_snapshot (ts cell:word 64)(pins:list(N*word 64)) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=pinned_word ts cell pins;holds:=fun m=>forall a,pinned_word ts cell pins a ->m a=old a|}.
intros m m' Same H a P;exact(eq_trans(Same a P)(H a P)).
Defined.
Import Qz149b Qzd6a Qz9ec Qzdb.
Open Scope N_scope.
End Qz149c.

Module Qz149d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz63 Qz4b Qz162 Qz17 Qz1 Qz159 Qz79b Qz5d2 Qz3ac Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz356 Qz40a.
Import Qz55f Qz558 Qz176 Qz153 Qz55d Qz154 Qz4c Qz64 Qz3e Qz7e.
Import Qz50 Qz955 Qz5a8 Qz586 Qz15a Qz183 Qz16f Qz15b Qz49 Qz187 Qz55b.
Import Qz956 Qz52b Qz186.
Import Qz39b Qz54c Qz157 Qzdb.
Import alignment byte.
Definition singleton_sender_cells (tab keys stride nodes leaf key:word 64)(a:word 64):Prop:=
(exists i,In i [0;8;32;40;56] /\a=(tab+n2w i)%w) \/a=node_field_word nodes leaf(n2w 24) \/
exists i,i<20 /\(a=byte_align(sender_leaf_key keys stride leaf+n2w i)%w \/a=byte_align(key+n2w i)%w).
Definition singleton_sender_view {F}(s:state 64 F) tab keys stride nodes leaf key:=
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 leaf /\valid_field s nodes leaf 24(n2w 160) /\
leaf<>n2w 0 /\~different_keys s(sender_leaf_key keys stride leaf)key 20.
Lemma singleton_view_index {F}(s:state 64 F) tab keys stride nodes leaf key accept:
singleton_sender_view s tab keys stride nodes leaf key ->accept nodes leaf ->resident_sender_index s tab key accept.
Proof.
intros(Size & Stride & Keys & Ns & Root & Tag & NZ & Same) Allowed.
exists keys,stride,nodes,leaf,(fun i=>i=leaf),(fun _:word 64=>n2w 160).
split;[exact Size|split;[exact Stride|split;[exact Keys|split;[exact Ns|split;[exact Root|split]]]]].
- intros i ->;split;[exact Tag|split;[lia|contradiction]].
- split;[reflexivity|intros i -> _;auto].
Qed.
Lemma singleton_view_frame {F}(s t:state 64 F) tab keys stride nodes leaf key:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,singleton_sender_cells tab keys stride nodes leaf key a ->memory t a=memory s a) ->
singleton_sender_view s tab keys stride nodes leaf key ->singleton_sender_view t tab keys stride nodes leaf key.
Proof.
intros Dom Endian Keep (Size & Stride & Keys & Ns & Root & [Tag InDom] & NZ & Equal).
assert(Header:forall i v,In i [0;8;32;40;56] ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v Listed [D W];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|left;exists i;auto]]. }
unfold singleton_sender_view;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split]]]]].
- split;[unfold node_link;rewrite Keep;[exact Tag|right;left;reflexivity]|rewrite Dom;exact InDom].
- split;[exact NZ|];intros(i & x & y & Bound & X & Y & D);apply Equal;exists i,x,y;split;[exact Bound|].
unfold loaded_byte,mem_load_byte in *;rewrite Dom,Endian,Keep in X by(right;right;exists i;auto).
rewrite Dom,Endian,Keep in Y by(right;right;exists i;auto);auto.
Qed.
Definition sender_snapshot (read:footprint)(old:word_heap):heap_assertion.
Proof.
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qz149d.

Module Qz149e.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz1457 Qz13e6.
Theorem allocated_builder_index_word {F}(storage:bool) root(start s t:state 64 F) a buf hp rv:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
heap_ptr_at s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->
(forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
reached root start(index_record_alloc storage)s ->has_word s(strlit "kb")buf ->
evaluate(index_record_alloc storage,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Buffer Away H Old High Setter At K Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ptr & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(heap_alloc_return _ mid (n2w(index_width storage)) ptr (path_code _ _ (proj1 M) _ _ Enter) eq_refl Get)as(base & Ptr & Grow & Hi & -> & Mem & G).
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow High);assert(Fit:w2n hp+index_width storage<=dimword 64)by(destruct storage;cbn[index_width] in *;change(w2n(n2w 32:word 64))with 32 in * || change(w2n(n2w 80:word 64))with 80 in *;pose proof(w2n_lt heap_limit);lia).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a).
transitivity(memory mid a);[|rewrite Mem;reflexivity].
refine(fill_index_record_apart storage root start a buf hp M Buffer Away Old Fit Setter _ _ rv Post _ (bind_same _ _ _) Tail).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
End Qz149e.

Module Qz149f.
Import Base.
Import words.
Import lemmas.
Import Qzd63 Qz46.
Open Scope N_scope.

Import Qzd62.
Definition active_regions bs pl rows n log bo arr region tx:=
withdrawal_block_regions bs pl rows n log bo arr (builder_base region)(builder_end region tx).
Lemma active_key_region bs pl rows n log bo arr region tx buf:
builder_buffer_binding region buf ->w2n buf+64<=w2n tx ->
exists b len,active_regions bs pl rows n log bo arr region tx b len /\w2n b<=w2n buf /\w2n buf+64<=w2n b+len.
Proof.
intros Bind End;destruct(bound_key_region region tx buf Bind End)as(L & H).
exists(builder_base region),(w2n(builder_end region tx)-w2n(builder_base region));split;[|lia].
unfold active_regions,withdrawal_block_regions;tauto.
Qed.
End Qz149f.

Module Qz14a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Import Qz1440.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Definition withdrawal_index_alloc_sites {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab,reached alloc_body s setter en ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord tab) ->
exists h r,heap_ptr_at en h /\w2n h<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready en h r /\
forall a,(active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a) ->separated_row_word h r a.
Theorem active_index_allocation_for_rows {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder buf cell pins rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start alloc_body s ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->
has_word s(strlit "kb")buf ->pinned_transaction_rows pins ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
pinned_sources s tx pins ->withdrawal_index_alloc_sites s bs pl rows n bo arr tx log builder cell pins ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M Base At Floor Prior Low Lo Hi K Off Group Pins Sites Run.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as C.
pose proof Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & _).
destruct(returning_marked_heap_floor alloc_body s t (w2n hp) rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Run)as(stop & Ptr & Grow).
assert(Range:heap_in_range s).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max A)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(alloc_body,s)
At eq_refl _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
assert(Keep:forall xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall a,(active_record_cells bs tx(xs++ys)a \/pinned_word tx cell pins a) ->memory t a=memory s a).
{ intros xs ys X Y All a Owned.
assert(Geo:w2n a+8<=w2n hp /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a)).
{ destruct Owned as[[Bound|[Bound|(r & b & len & R & Seg & Cell)]]|Pin].
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- destruct(proj1 All r R)as(Ready & Apart);pose proof(instance_span s hp r b len Ready Seg)as Span.
pose proof(Apart _ _ _ _ Region Seg)as Away;unfold segment_apart in Away;unfold contained_word in Cell;lia.
- refine(pinned_scratch_geometry_for_rows s bs pl rows n bo arr tx log builder buf hp cell pins Group H _ Hi ltac:(lia) Off
(fun off tab I=>proj2(proj1(Pins off tab I))) a Pin).
exists base0,size0;split;[exact Region|lia]. }
refine(allocated_builder_index_word false alloc_body s s t a buf hp rv Ms ltac:(pose proof(w2n_lt tx);lia) (proj2 Geo) H (proj1 Geo) Max _ (reached_root _ _) K Run).
intros vs cmd ls rt en fin val Look Site Do;lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(builder_fill_setter_source false s en C Site)as(tab & key & value & Name & Tab & Key & Val).
destruct(Sites hp xs ys H X Y All en tab Site Name)as(top & r & Hp & Lim & <- & Ready & Sep).
exact(separated_row_set_word en fin top r key value val a Ready Hp Lim (path_mapped _ _ _ _ Ms Site) Tab Key Val Do (Sep a Owned)). }
split.
- refine(active_sparse_frame s t bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(alloc_body,s) C eq_refl _ _ Run).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer)(alloc_body,s) C eq_refl _ _ Run).
+ intros xs ys X Y All a Owned;exact(Keep xs ys X Y All a (or_introl Owned)).
- intros a Owned;exact(Keep old fresh B T Gr a(or_intror Owned)).
Qed.
End Qz14a0.

Module Qz14a1.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1441 Qz14a0 Qz63d Qz634.
Definition builder_index_destination {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab h,reached alloc_body s setter en ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord tab) ->
heap_ptr_at en h ->exists r,table_address r=tab /\reusable_instance_ready en h r /\apart_from(builder_protected_segments bs tx(old++fresh))r.
Theorem builder_destination_alloc_sites_for_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:
code s=guest_table ->88<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
builder_index_destination s bs pl rows n bo arr tx log builder ->withdrawal_index_alloc_sites s bs pl rows n bo arr tx log builder cell pins.
Proof.
intros C Low Before Off G Pin Dest hp old fresh H Bl Tx Gr en tab At Name.
destruct G as(h & xs & ys & P & Al & Max & BFit & TFit & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) At eq_refl)as(next & Heap & Grow & Limit).
destruct(Dest hp old fresh H Bl Tx Gr en tab next At Name Heap)as(r & Key & Ready & Apart).
exists next,r;split;[exact Heap|split;[exact Limit|split;[exact Key|split;[exact Ready|]]]].
exact(separated_builder_snapshot_for_rows s bs tx cell pins old fresh hp _ next r Low Before BFit TFit Off Pin Tx Gr Grow Apart).
Qed.
End Qz14a1.

Module Qz14a2.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz1457 Qz13e6.
Import Qz13e7 Qz654 Qz2f4 Qz431 Qz19d.
Definition fill_setter_call (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Example fill_routines_no_setter:
forallb(excluded_entry fill_setter_call builder_fill_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section BeforeSet.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64).
Hypothesis M:mapped start.
Definition index_before_set p:=forall(s en:state 64 F)site,reached root start p s ->
has_word s(strlit "kb")buf ->has_word s(strlit "rec")rec ->
reached p s site en ->fill_setter_call site=true ->memory en a=memory s a.
Lemma preceding_fill_step p q:
excludes_site fill_setter_call builder_fill_member p=true ->
framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->
index_norm root start a buf rec p ->index_before_set q ->index_before_set(Seq p q).
Proof.
intros No K R P Q s en site Visit KB Rec At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ (proj1 M) _ _ Visit) No Tail)as Bad;congruence.
- lazymatch goal with Run:evaluate(p,s)=(None,_)|-_=>
rewrite <- (P _ _ (reached_child _ _ _ _ _ _ Visit (seq_left_run _ _ _)) KB Rec Run);
apply(Q mid en site (reached_child _ _ _ _ _ _ Visit Edge));[unfold has_word;rewrite(framed_sound _ _ K _ _ _ Run Logic.I);exact KB|
unfold has_word;rewrite(framed_sound _ _ R _ _ _ Run Logic.I);exact Rec|exact Tail|exact Mark] end.
Qed.
Lemma final_fill_set args e:index_before_set (Seq(Call(Some(None,None))(strlit "htab_set")args)(panLang.Return e)).
Proof.
intros s en site Visit KB Rec At Mark;pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|];inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(_ & <-)|(body & u & E & Next)];[reflexivity|];inversion E;subst.
lazymatch goal with H:Qz7e.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) E)) No Next)as Bad;congruence.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(p & u & E & _)];[discriminate Mark|inversion E].
Qed.
End BeforeSet.
Theorem builder_fill_to_setter {F} storage root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
w2n a+8<=w2n rec ->w2n rec+index_width storage<=dimword 64 ->index_before_set root start a buf rec(index_fields storage).
Proof.
intros M Fit Away Old Room;destruct storage;cbn[index_width]in Room;
cbn[index_fields allocated_index_fields function_body guestFn_idx_start_account guestFn_idx_start_storage body].
all: repeat first[apply final_fill_set;exact M|apply preceding_fill_step;[exact M|reflexivity|reflexivity|reflexivity| |]|
apply index_norm_seq;[reflexivity|reflexivity| |]|apply index_norm_if|
solve[apply(index_norm_apart_key root start a buf rec _ M Fit Away);unfold index_key_piece;auto 6]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 0);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 8);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 16);lia]].
all:intros st t At K R Run.
all:first[exact(index_record_zero st t rec a (path_code _ _ (proj1 M) _ _ At) R Room Old Run)|
eapply(index_record_copy st t rec _ a (path_code _ _ (proj1 M) _ _ At) R Room Old);exact Run].
Qed.
End Qz14a2.

Module Qz14a3.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz1457 Qz13e6.
Import Qz13e7 Qz654 Qz2f4 Qz431.
Import Qz14a2 Qz31f Qz320 Qz19d.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Theorem builder_allocation_setter_older_words {F}storage(s en:state 64 F)hp buf:
let allocation:=index_record_alloc storage in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached allocation s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof.
intros allocation M Hp Max KB Fit At a Old Away;pose proof(proj1 M)as C.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
assert(Mark:fill_setter_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
change(memory caller a=memory s a).
destruct(reach_first _ _ _ _ Site)as[(<- & <-)|(sub & y & E & Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) E)as Visit.
change(child_run(DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(index_width storage))](index_fields storage))s sub y)in E;inversion E;subst.
- lazymatch goal with H:Qz7e.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ C _ _ Visit) No Next)as Bad;congruence.
- lazymatch goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Ebody Els Eshape;rewrite <-Ebody,<-Els in *|discriminate Look].
lazymatch goal with Run:evaluate(?p,?st)=(Some(panSem.Return ?v),?mid)|-_ =>
destruct(heap_alloc_return st mid (n2w(index_width storage)) v (eq_trans eq_refl C) eq_refl Run)as(base & Ptr & Grow & Hi & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Grow Max).
assert(Width:w2n(n2w(index_width storage):word 64)=index_width storage)by(destruct storage;reflexivity).
rewrite Width in Grow.
lazymatch type of Next with reached _ ?st _ _=>
transitivity(memory st a);[refine(builder_fill_to_setter storage allocation s a buf hp M Fit Away Old ltac:(pose proof(w2n_lt heap_limit);lia)
st caller site Visit _ (bind_same _ _ _) Next Mark);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact KB|
change(memory u a=memory s a);rewrite Mem;reflexivity] end.
Qed.


Theorem allocation_setter_older_words {F}(s en:state 64 F)hp buf:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached alloc_body s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof. exact(builder_allocation_setter_older_words false s en hp buf). Qed.
End Qz14a3.

Module Qz14a4.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1441 Qz14a0 Qz63d Qz634.
Import Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz67b Qz2f5.
Definition incoming_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\reusable_instance_ready s hp r /\
apart_from(builder_protected_segments bs tx(old++fresh))r /\
apart_from(fun b len=>b=buf /\len=64)r.
Example fill_preserves_builder_index:
forallb(Qz2f5.entry_ok (builder_index_name false) builder_fill_member)(functions guestAst)=true /\
keeps_key (builder_index_name false) builder_fill_member alloc_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem incoming_index_destination {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped s ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
incoming_builder_index s bs pl rows n bo arr tx log builder buf ->
builder_index_destination s bs pl rows n bo arr tx log builder.
Proof.
intros M KB Fit G Layout hp old fresh H Bl Tx Gr en tab h At Name Heap.
destruct G as(h0 & xs & ys & P & Al & Max & _);unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(Layout hp old fresh H Bl Tx Gr)as(r & Global & Ready & Apart & Scratch).
rewrite(proj2(reached_keeps_key _ _ (proj1 fill_preserves_builder_index) _ _ _ _ (proj1 M)(proj2 fill_preserves_builder_index) At)),Global in Name;injection Name as <-.
exists r;split;[reflexivity|split;[|exact Apart]].
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked (proj1 M) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) At eq_refl)as(next & P & Grow & Limit).
unfold heap_ptr_at in P;rewrite Heap in P;injection P as <-.
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame s en hp h _ _ _ (table_lanes r) _ Content Grow Width eq_refl
(reached_domain _ _ _ _ At)(reached_byte_order _ _ _ _ At) _).
intros b len a Seg Cell;destruct(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
pose proof(Scratch buf 64 b len (conj eq_refl eq_refl) Seg)as Away.
apply(allocation_setter_older_words s en hp buf M H Max KB Fit At a);unfold contained_word in Cell;unfold segment_apart in Away;lia.
Qed.
End Qz14a4.

Module Qz14a5.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd62.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz67b Qz942 Qz1443 Qz1444 Qz14a4 Qz1441 Qz1433 Qzdf8 Qz13e7.
Definition active_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r.
Lemma active_index_before_allocation {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:
active_builder_index s bs pl rows n bo arr tx log region buf ->incoming_builder_index s bs pl rows n bo arr tx log region buf.
Proof.
intros Active hp old fresh H Bl Tx Gr;destruct(Active hp old fresh H Bl Tx Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
exists r;exact(conj Name(conj(fresh_instance_is_reusable s hp r Ready)(conj Apart Scratch))).
Qed.
Definition fresh_index_names:=Eval vm_compute in call_closure 5000 [] [strlit "state_fresh_tx"].
Definition fresh_index_routines f:=existsb(fun k=>bool_decide(k=f))fresh_index_names.
Example fresh_keeps_index_global:
forallb(Qz2f5.entry_ok (builder_index_name false) fresh_index_routines)(functions guestAst)=true /\
keeps_key (builder_index_name false) fresh_index_routines Qz996.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz14a5.

Module Qz14a6.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz67b Qz1428 Qz66d Qz679.
Import Qz681 Qz67d.
Theorem publish_account_property_frame {F}(s t:state 64 F)ad heap tab key ret (owns:state 64 F->word 64->Prop) segments:
mapped s ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
has_word s(strlit "ad")ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->has_word s(strlit "addr")key ->
builder_index s heap tab 20 24 segments (fun u=>owns(state_frame u)) ->
framed_builder_value s segments (fun u=>owns(state_frame u)) ad ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_publish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ad /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
builder_index t stop tab 20 24 segments (fun u=>owns(state_frame u)) /\outer_values t tab (owns(state_frame t)) /\owns(state_frame t)ad /\builder_segments_agree s t segments.
Proof.
intros M H Al High Base Ad Tab Key Table New Bounds Query Fit Run.
destruct(returning_sequence (Call(Some(None,None))_ _) _ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(returning_local_call s mid None _ _ Call)as(b & ls & sh & v & z & Entry & E & Frame & Loc).
destruct Entry as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn [extra.OPT_MMAP eval]in Args;rewrite Tab,Key,Ad in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?en)=_=>set(entry:=en)in * end.
rewrite evaluate_eqn in Back;cbn [evaluate_body eval]in Back;rewrite Loc in Back;change(FLOOKUP(restored_bindings s None (v)) (strlit "ad"))with(FLOOKUP(locals s)(strlit "ad"))in Back;rewrite Ad in Back;injection Back as <- <-.
destruct(publish_builder_index entry z tab heap key ad v 20 24 3 segments (fun u=>owns(state_frame u)) Table New Bounds Query Fit H Al High Base (or_introl(or_introl eq_refl)) eq_refl M eq_refl eq_refl eq_refl E)
as(stop & Ptr & Align & Space & Index & Rows).
assert(Kept:builder_segments_agree entry z segments).
{ destruct Table as[Empty|(Live & _)].
- exact(proj2(proj2(first_owned_table_insert entry z tab heap 20 24 segments key ad v Empty Bounds H High M eq_refl eq_refl eq_refl E))).
- exact(proj2(insert_around_segments entry z tab heap key ad v 20 24 3 segments Live Bounds Query Fit H Al High Base (or_introl(or_introl eq_refl)) eq_refl M eq_refl eq_refl eq_refl E)). }
split;[reflexivity|exists stop;split;[change(heap_ptr_at(state_frame mid)stop);rewrite Frame;exact Ptr|split;[exact Align|split;[exact Space|]]]].
change(builder_index(state_frame mid)stop tab 20 24 segments (fun u=>owns(state_frame u)) /\outer_values(state_frame mid)tab(owns(state_frame mid)) /\owns(state_frame mid)ad /\builder_segments_agree s (state_frame mid) segments);rewrite Frame;exact(conj Index(conj Rows(conj(New z Kept) Kept))).
Qed.
End Qz14a6.

Module Qz14a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz1421.
Definition account_publish_mark(p:prog 64):=match p with
|Seq(Call _ f [Var Global tab;Var Local addr;Var Local ad])(panLang.Return(Var Local x))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "bal_accounts" /\addr=strlit "addr" /\ad=strlit "ad" /\x=strlit "ad")
|_=>false end.
Example account_publish_observer:forallb(excluded_entry account_publish_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry account_publish_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem account_publish_alignment {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ensure_publish s ->
heap_ptr_at s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(source_selected_heap account_publish_mark (proj1 account_publish_observer)(proj2 account_publish_observer)
eq_refl eq_refl eq_refl start s ensure_publish M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End Qz14a7.

Module Qz14a8.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qzc2c Qz195.
Theorem account_header_allocation {F}(s t:state 64 F)ad accounts key rv:
mapped s ->heap_ptr_at s ad ->sourceBase<=w2n ad ->w2n ad<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
exists entry fin tab1,reached ensure_allocate s ensure_fields entry /\evaluate(ensure_fields,entry)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped entry /\heap_ptr_at entry tab1 /\sourceBase<=w2n tab1<=w2n heap_limit /\aligned 3 tab1 /\
has_word entry(strlit "ad")ad /\w2n ad+40<=w2n tab1 /\FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts) /\
has_word entry(strlit "addr")key /\memory entry=memory s /\memaddrs entry=memaddrs s /\be entry=be s.
Proof.
intros M H Low High Table Key Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root ensure_allocate s) Run)as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl Call)as(p & Ptr & Grow & Limit & -> & Mem & G) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
set(tab1:=heap_next ad(n2w 40)).
specialize(Grow High);change(w2n ad+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Call M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord accounts));rewrite G,FLOOKUP_UPDATE;exact Table).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Endian & _).
exists entry,u,tab1;split;[exact At|split;[exact Tail|split;[exact Exit|split;[exact Me|split;[exact He|]]]]].
split;[split;[lia|exact Limit]|split;[apply aligned_align|split;[exact(bind_same _ _ _)|split;[exact Grow|split;[exact Te|]]]]].
split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact(conj Mem(conj Dom Endian))].
Qed.
End Qz14a8.

Module Qz14a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz1421.
Import Qz14a7 Qz431 Qz3e Qz1422 Qz4c1.
Definition account_mutators:=Eval vm_compute in grow_preparation 12 [strlit "htab_new";strlit "lst_new";strlit "htab_set"].
Definition account_mutator f:=existsb(fun k=>bool_decide(f=k))account_mutators.
Example no_nested_account_publish:forallb(excluded_entry account_publish_mark account_mutator)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition preserves_publish_addr(p:prog 64):=forall F(s t:state 64 F),code s=guest_table ->reached p s ensure_publish t ->
FLOOKUP(locals t)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Lemma excluded_publish_addr p:excludes_site account_publish_mark account_mutator p=true ->preserves_publish_addr p.
Proof.
intros Ex F s t C At;discriminate(excluded_reach account_publish_mark account_mutator no_nested_account_publish _ _ _ _ C Ex At).
Qed.
Lemma seq_publish_addr a p:excludes_site account_publish_mark account_mutator a=true ->
framed(strlit "addr")a=true ->preserves_publish_addr p ->preserves_publish_addr(Seq a p).
Proof.
intros Ex Frame Tail F s t C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- exact(excluded_publish_addr _ Ex F _ _ C More).
- match goal with Run:evaluate(_,_)=_ |- _=>rewrite(Tail F _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Run)C) More);exact(framed_sound _ _ Frame _ _ _ Run Logic.I) end.
Qed.
Lemma binding_publish_addr k sh f args p:account_mutator f=true ->k<>strlit "addr" ->
preserves_publish_addr p ->preserves_publish_addr(DecCall k sh f args p).
Proof.
intros Allowed Other Tail F s t C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- match goal with Enter:Qz7e.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body account_publish_mark account_mutator no_nested_account_publish _ _ _ _ _ _ C Enter Allowed)as Ex;
pose proof(excluded_reach account_publish_mark account_mutator no_nested_account_publish _ (set_locals ls(dec_clock s)) _ _ C Ex More)as Bad;discriminate Bad end.
- lazymatch type of More with reached _ ?u _ _=>assert(Cu:code u=guest_table)by(match goal with Run:evaluate(_,_)=_ |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C) end);rewrite(Tail F u t Cu More) end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem account_publish_addr:preserves_publish_addr ensure_fields.
Proof.
unfold ensure_fields,ensure_allocate,first_record_value;cbn [function_body guestFn_bal_ensure_account body].
repeat first[apply seq_publish_addr;[vm_compute;reflexivity|reflexivity|]|
apply binding_publish_addr;[vm_compute;reflexivity|discriminate|]|apply excluded_publish_addr;vm_compute;reflexivity].
Qed.
End Qz14a9.

Module Qz14aa.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qzcda Qz1430 Qzcd8 Qzd63.
Definition directory_segments (tab last hp base:word 64) len :=
88<=w2n base /\24<=len /\w2n base+len<=w2n hp /\
(w2n base+len<=w2n tab \/ w2n last<=w2n base).
Theorem initialized_empty_account_directory {F}(s:state 64 F)tab buf hp:
initialized_builder_tables s tab buf builder_rows ->w2n buf<=w2n hp ->
exists last,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last) /\w2n tab+88<=w2n last /\w2n last<=w2n buf /\
empty_owned_table s hp tab 20 24 (directory_segments tab last hp).
Proof.
intros (last & Name & Size & Empty & Rest) Fit.
assert(Index:FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last))by(destruct Rest as(b & Index & _);exact Index).
assert(Low:w2n last<=w2n buf)by(destruct Rest as(b & _ & S & _ & c & _ & T & _ & U);cbn in U;lia).
exists last;split;[exact Name|split;[exact Index|split;[exact Size|split;[exact Low|]]]].
destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros base len (_ & _ & _ & Away);destruct Layout as((TN & NO & _) & TK & KN & _).
unfold table_outside_segment,segment_apart;destruct Away;[repeat split;left;lia|repeat split;right;lia].
Qed.
End Qz14aa.

Module Qz14ab.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Theorem pushed_builder_layout {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let slots:=if spare then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\forall later:word 64,w2n hp<=w2n later ->
builder_list_layout t l base later (count+1) slots width frame.
Proof.
intros M H Limit L W ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run;cbn zeta.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Room).
destruct(spare_list_slot s t l data (n2w count)(n2w cap)(n2w width) rv L W D Nn K Lt Run)as(-> & Count & Keep).
split;[reflexivity|intros later High;split].
+ unfold vector_words;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold gas_cell;rewrite Keep;[exact D|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact K|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
+ split;[lia|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst count.
destruct(full_builder_slot s t l hp cap width rv M H Limit (proj2 Fit) L W Nn K Run)as(-> & Base & Number & Capacity & End & Keep).
split;[reflexivity|intros later High;split;[exact(conj Base(conj Number Capacity))|]].
split;[lia|split;[lia|split;[exact Width|split;[nia|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|split;[left;exact Old|exact Header]].
Qed.
End Qz14ab.

Module Qz14ac.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz14ab Qz13e0.
Theorem appended_index_layout {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\ w2n l+24<=w2n base /\
forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later (count+1) slots width frame.
Proof.
intros M H High L W Id BeforeData BeforeHeap Layout E;cbn zeta.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:builder_list_layout entry l data hp count cap width frame)by exact Layout.
destruct(pushed_builder_layout entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w width)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn [evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
split;[reflexivity|split;[exact Below|]];intros later HighLater.
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*width).
{ unfold ptr;rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia. }
assert(Keep:forall off,off<=16 ->gas_cell u l off=gas_cell z l off).
{ intros off Bound;unfold gas_cell;rewrite Cells;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt base);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))].
change(vector_words u l base (count+1) slots);unfold vector_words;rewrite !Keep by lia;exact Words.
Qed.
End Qz14ac.

Module Qz14ad.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e0 Qz885.
Import Qz14ac.
Theorem builder_upsert_layout {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr base used slots,rv=ValWord ptr /\w2n l+24<=w2n base /\ w2n base<=w2n ptr /\w2n ptr+width<=w2n base+slots*width /\
((base=data /\slots=cap) \/(base=hp /\slots=cap*2)) /\ (used=count \/used=count+1) /\forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later used slots width frame.
Proof.
intros M H High L W Id BelowL BelowH Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(upsert_found_slot data count width 0 start z rv ltac:(lia) P J N Sz R)as(j & Lt & ->).
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
exists(data+n2w(j*width))%w,data,count,cap;split;[reflexivity|split;[exact BelowL|]].
rewrite Addr;split;[lia|split;[lia|split;[left;auto|split;[now left|]]]];intros later HighLater.
assert(Mem:memory z=memory s)by exact(f_equal (@memory 64 F) Fr).
split;[change(vector_words z l data count cap);unfold vector_words,gas_cell;rewrite Mem;exact(proj1 Layout)|].
split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a A;destruct(Apart a A)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
destruct(appended_index_layout q z l data hp count cap width frame idx rv (mapped_preserved _ _ _ _ R M) Hq High Lq Wq Iq BelowL BelowH Aq Final)as(-> & Below & Post).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
destruct(Post hp (N.le_refl _))as(_ & Size & _ & _ & Limit & _).
assert(Addr:w2n(base+n2w count*n2w width)%w=w2n base+count*width)by(rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia).
exists(base+n2w count*n2w width)%w,base,(count+1),slots;split;[reflexivity|split;[exact Below|]].
rewrite Addr;split;[lia|split;[nia|split;[unfold base,slots;destruct(count<?cap);auto|split;[now right|exact Post]]]].
Qed.
End Qz14ad.

Module Qz14ae.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
End Qz14ae.

Module Qz14af.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Import Qz14ae Qz1465 Qz194.
Inductive builder_row_kind:= BalanceRow | CodeRow | StorageRow.
Definition row_function kind:=match kind with BalanceRow=>guestFn_add_balance_change|CodeRow=>guestFn_add_code_change|StorageRow=>guestFn_add_storage_write end.
Definition row_width kind:N:=match kind with CodeRow=>24|_=>40 end.
Definition row_list kind:exp 64:=match kind with BalanceRow=>panLang.Load One(increment(strlit "ad")(n2w 16))|CodeRow=>panLang.Load One(increment(strlit "ad")(n2w 32))|StorageRow=>loc "l" end.
Definition row_fields kind:=match kind with BalanceRow=>balance_entry_fields|CodeRow=>code_entry_fields|StorageRow=>storage_value_fields end.
Definition row_update kind:=indexed_row_tail(row_width kind)(row_list kind)(row_fields kind).


Definition row_values {F}kind(s:state 64 F):=match kind with CodeRow=>exists c len,has_word s(strlit "code")c /\has_word s(strlit "code_len")len
| _=>exists payload,FLOOKUP(locals s)(strlit(match kind with BalanceRow=>"post_balance"|_=>"new_value"end))=Some payload /\shape_of payload=Comb[One;One;One;One] end.
End Qz14af.

Module Qz14b0.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Import Qz14ae Qz1465 Qz194.
Import Qz31f Qz14af Qz4d1 Qz46b Qz2f4 Qz320 Qz5f5 Qz634.
Definition upsert_head(p:prog 64):=match p with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ f _ (Seq (Store _ _) (panLang.Return (Var Local k)))))))=>
bool_decide(f=strlit "lst_push") &&bool_decide(k=strlit "e")|_=>false end.
Definition upsert_name(f:funname):=bool_decide(f=strlit "lst_upsert_idx").
Example upsert_entry_checked:
forallb(declaration_origin upsert_head upsert_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent upsert_head(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example upsert_calls_checked:
List.Forall(fun p=>exists kind,p=row_update kind)(guest_sites(Qz4d1.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call).
Proof. assert(Sites:guest_sites(Qz4d1.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call=
[row_update StorageRow;row_update BalanceRow;row_update CodeRow])by(vm_compute;reflexivity).
rewrite Sites;constructor;[exists StorageRow;reflexivity|constructor;[exists BalanceRow;reflexivity|constructor;[exists CodeRow;reflexivity|constructor]]]. Qed.
End Qz14b0.

Module Qz14b1.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Import Qz14ae Qz1465 Qz194.
Import Qz31f Qz14af Qz4d1 Qz46b Qz2f4 Qz320 Qz5f5 Qz634.
Import Qz14b0 Qz638 Qz141b Qz384.
Definition row_list_pointer {F}(kind:builder_row_kind)(s:state 64 F)l:=match kind with
|StorageRow=>has_word s(strlit "l")l
|BalanceRow=>exists ad,has_word s(strlit "ad")ad /\gas_cell s ad 16=panSem.Word l
|CodeRow=>exists ad,has_word s(strlit "ad")ad /\gas_cell s ad 32=panSem.Word l end.
Lemma row_list_source {F}kind(s:state 64 F)l:eval s(row_list kind)=Some(ValWord l) ->row_list_pointer kind s l.
Proof. destruct kind;intros E;[exact(local_field_pointer s _ 16 l E)|exact(local_field_pointer s _ 32 l E)|exact E]. Qed.
End Qz14b1.

Module Qz14b2.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Definition account_upsert(p:prog 64):=match p with
|DecCall _ _ f [panLang.Load _ _;_;_] _=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Definition account_binding(p:prog 64):=match p with
|DecCall k One f [Var Local x] _=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(x=strlit "addr")|_=>false end.
Example account_row_origins:
forallb(declaration_origin account_upsert(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent account_upsert account_binding)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma account_binding_shape p:account_binding p=true ->exists tail,p=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]tail.
Proof.
destruct p;try discriminate;match goal with |-context[DecCall ?k ?sh ?f ?args ?tail]=>destruct sh,args as[|a rest];try discriminate;destruct rest;try discriminate;destruct a;try discriminate end.
all:match goal with |-context[Var ?vk _]=>destruct vk;try discriminate end.
cbn [account_binding];intro E;repeat rewrite Bool.andb_true_iff in E;destruct E as((K & Name) & X);apply bool_decide_spec in K,Name,X;subst;eauto.
Qed.
Lemma account_row_entry {F} root(start caller:state 64 F) q:
code start=guest_table ->excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true ->account_upsert root=false ->
reached root start q caller ->account_upsert q=true ->
exists en fin ptr,reached root start(function_body guestFn_bal_ensure_account)en /\
evaluate(function_body guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ptr)),fin) /\
has_word caller(strlit "ad")ptr /\state_frame caller=state_frame fin.
Proof.
intros C Safe Off At Mark;destruct account_row_origins as(D & Parents).
destruct(reached_incoming account_upsert account_binding (fun _=>false) D Parents root start caller q C Safe Off At Mark)
as(p & u & Visit & Edge & [Parent|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct(account_binding_shape p Parent)as(tail & ->).
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
all:match goal with Enter:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof Enter as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ RetShape|discriminate Look] end.
- discriminate Mark.
- destruct val as[[ptr]| |];try discriminate RetShape.
eexists _,_,_;split;[eapply reached_child;[exact Visit|eapply bound_run;eassumption]|split;[eassumption|split;[apply bind_same|reflexivity]]].
Qed.
End Qz14b2.

Module Qz14b3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5f5 Qz5da Qz31c Qz4b Qz1a3.
Import Qz634 Qz63d Qz3.
Import Qz5f4 Qz162 Qzfe1 Qz63b.
Definition builder_list_observer(p:prog 64):=table_set_entry_observer p ||incorporation_factory p ||
match p with
|DecCall k _ f [Const n] _=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "alloc") &&(w2n n=?40)
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ f _ _))))=>bool_decide(f=strlit "lst_push")
|_=>false end.
Example builder_list_observed:forallb(excluded_entry builder_list_observer Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz14b3.

Module Qz14b4.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Import Qz14b2.
Import Qz12 Qz14b3 Qz186 Qz15b.
Lemma installed_table_floor {F}(s:state 64 F) tab ks ns ord pos size stride cap (hp:word 64):
mapped s ->insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->sourceBase<=w2n hp.
Proof.
intros M ((TN & NO & _) & _ & _ & _ & _ & (Dom & _) & _) Bound.
rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;pose proof(ordinary_cell _ Dom);lia.
Qed.
Lemma builder_root_floor {F}(s:state 64 F)tab hp:mapped s ->builder_accounts_layout s tab hp ->sourceBase<=w2n hp.
Proof.
intros M [(ks & ns & ord & half & Layout & _ & _ & _ & _ & _ & _ & End & _)|
(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _ & _ & _ & _ & _ & _ & End)];
eapply installed_table_floor;eassumption.
Qed.
End Qz14b4.

Module Qz14b5.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz2ff Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz1430.
Theorem fill_resident_account_root {F}(start s t:state 64 F)ad tab1 accounts rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values t accounts (resident_account_lists t (with_builder_region residents ad end_fields)) /\resident_account_lists t (with_builder_region residents ad end_fields) ad /\builder_segments_agree s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(ensure_account_publish_frame s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(publish_table_key caller fin rv (proj1 Mc) Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Ms) Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(extend_builder_index s caller ad stop accounts 20 24 3 segments (fun u=>resident_account_lists u residents) In ltac:(lia) Dom (reached_byte_order _ _ _ _ At) eq_refl (or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own))) Before)as Index.
pose proof(account_region_owns_resident_lists caller (n2w 0) ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop segments residents (New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia)) ltac:(lia) L1 D1 L2 D2 L3 (proj1 D3))as Member.
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,with_builder_region segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len [B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(publish_account_property_frame caller fin ad stop accounts key rv (fun u=>resident_account_lists u(with_builder_region residents ad stop)) (with_builder_region segments ad stop) Mc Hc
(account_publish_alignment start caller stop M Base (reached_trans _ _ _ _ _ _ Enter At) Hc) (proj2 D3) Floor AdC Tc Key (resident_builder_index_extend caller stop accounts _ residents ad stop Index) Member Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell]) Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
split;[exact Result|exists stop,hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad stop)(fun u=>resident_account_lists u(with_builder_region residents ad stop)) /\outer_values(state_frame t)accounts (resident_account_lists(state_frame t)(with_builder_region residents ad stop)) /\resident_account_lists(state_frame t)(with_builder_region residents ad stop)ad /\builder_segments_agree s (state_frame t) segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qz14b5.

Module Qz14b6.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qz14b5 Qz1430.
Theorem allocate_resident_account {F}(start s t:state 64 F)ad accounts key rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values t accounts (resident_account_lists t(with_builder_region residents ad end_fields)) /\resident_account_lists t(with_builder_region residents ad end_fields)ad /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
destruct(fill_resident_account_root start entry fin ad tab1 accounts rv segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun u=>resident_account_lists u residents) Mem Dom Endian In) Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & Ptr & Align & Size & Room & Next & Values & Resident & Kept).
split;[exact Result|exists end_fields,hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values(state_frame t)accounts (resident_account_lists(state_frame t)(with_builder_region residents ad end_fields)) /\resident_account_lists(state_frame t)(with_builder_region residents ad end_fields)ad /\builder_segments_agree s (state_frame t) segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qz14b6.

Module Qz14b7.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qzc2c Qz195.
Theorem account_lookup_paths {F}(s t:state 64 F)accounts key ptr (owns:word 64->Prop):
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
outer_values s accounts owns ->evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
(owns ptr /\state_frame t=state_frame s) \/exists entry fin,
reached(function_body guestFn_bal_ensure_account)s ensure_allocate entry /\evaluate(ensure_allocate,entry)=(Some(panSem.Return(ValWord ptr)),fin) /\
state_frame entry=state_frame s /\has_word entry(strlit "addr")key /\state_frame t=state_frame fin.
Proof.
intros M Table Key Owned Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (function_body guestFn_bal_ensure_account)s) Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(ensure_allocate,entry)=(Some(panSem.Return(ValWord ptr)),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
change (match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry) with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(ensure_allocate,mid)end=(Some(panSem.Return(ValWord ptr)),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct (_<=?_)in Tail;inversion Tail;subst.
split;[exact(outer_hit_owned get z accounts key ptr owns (proj1 M) eq_refl eq_refl Owned Call)|rewrite Exit;exact Fr].
Qed.
End Qz14b7.

Module Qz14b8.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Import Qz14b2.
Import Qz12 Qz14b3 Qz186 Qz15b.
Import Qz1428 Qz1423 Qz69a Qz69c.
Theorem builder_index_values {F}(s:state 64 F)hp tab size stride segments owns:
builder_index s hp tab size stride segments owns ->builder_table_layout s tab hp size stride /\outer_values s tab (owns s).
Proof.
intros[Empty|(Live & Rows)].
- destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
split;[left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]];intros b len Bad;contradiction|left;exact Root].
- split.
+ right;destruct Live as(ks & ns & ord & half & pos & next & _ & Rest);exists ks,ns,ord,half,pos,next;split;[exact I|exact Rest].
+ eapply live_outer_values;[exact Live|eapply terminal_table_mono;[|exact Rows]].
intros v H;exact(H s (fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma table_address_floor {F}(s:state 64 F)hp tab size stride:mapped s ->builder_table_layout s tab hp size stride ->sourceBase<=w2n tab.
Proof.
intros M [(ks & ns & ord & half & Layout & _)|(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _)];
destruct Layout as(_ & _ & _ & _ & _ & (Dom & _) & _);rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;exact(proj1(ordinary_cell _ Dom)).
Qed.
End Qz14b8.

Module Qz14b9.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Theorem ensure_resident_account_frame {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun u=>resident_account_lists u resident') /\resident_account_lists t resident' ptr /\
builder_segments_agree s t segments /\(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=with_builder_region residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) In)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
destruct(account_lookup_paths s t accounts key ptr (resident_account_lists s residents) Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,residents;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Fr;exact In|split;[change(resident_account_lists(state_frame t) residents ptr);rewrite Fr;exact Member|split;[intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity|left;reflexivity]]].
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun u=>resident_account_lists u residents))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Pre;exact In).
destruct(allocate_resident_account start entry fin hp accounts key (ValWord ptr) segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Bounds Query Fit Tail)
as(Result & end_fields & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(with_builder_region residents hp end_fields);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun u=>resident_account_lists u(with_builder_region residents hp end_fields)));rewrite Exit;exact Next|split].
* change(resident_account_lists(state_frame t)(with_builder_region residents hp end_fields)hp);rewrite Exit;exact Member.
* split.
-- intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
-- right;exists end_fields;split;[lia|reflexivity].
Qed.

Theorem ensure_resident_account {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun u=>resident_account_lists u resident') /\resident_account_lists t resident' ptr /\
(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=with_builder_region residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
destruct(ensure_resident_account_frame start s t hp accounts key ptr segments residents M B Enter H Al High Older Table Key In Bounds Query Fit Run)
as(next & more & regions & Ptr & A & Grow & Ext & Sized & Index & Lists & Kept & Shape).
exists next,more,regions;exact(conj Ptr(conj A(conj Grow(conj Ext(conj Sized(conj Index(conj Lists Shape))))))).
Qed.
End Qz14b9.

Module Qz14ba.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qzc2c Qz195.
Theorem account_setup_paths {F}(s t:state 64 F)accounts key rv:
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
state_frame t=state_frame s \/exists entry fin,
reached(function_body guestFn_bal_ensure_account)s ensure_allocate entry /\evaluate(ensure_allocate,entry)=(Some(panSem.Return rv),fin) /\
state_frame entry=state_frame s /\has_word entry(strlit "addr")key /\state_frame t=state_frame fin.
Proof.
intros M Table Key Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (function_body guestFn_bal_ensure_account)s) Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(ensure_allocate,entry)=(Some(panSem.Return rv),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
change (match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry) with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(ensure_allocate,mid)end=(Some(panSem.Return rv),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct (_<=?_)in Tail;inversion Tail;subst.
rewrite Exit;exact Fr.
Qed.
End Qz14ba.

Module Qz14bb.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14b9 Qz14b2 Qz2f4 Qz320 Qz39b Qz13de.
Definition resident_directory_entry {F}(en:state 64 F) frame :=
exists hp accounts key segments residents,
heap_ptr_at en hp /\ aligned 3 hp /\ w2n hp<=w2n heap_limit /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ has_word en(strlit "addr")key /\
builder_index en hp accounts 20 24 segments(fun u=>resident_account_lists u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->Qz13de.outside_bytes x b len).
Theorem resident_account_row_layout {F} root(start before caller:state 64 F) q frame ad off width l:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root before ->
excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true ->account_upsert root=false ->
(forall en,reached root before(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame) ->
reached root before q caller ->account_upsert q=true ->has_word caller(strlit "ad")ad ->
(off=16 /\width=40 \/ off=32 /\width=24) ->gas_cell caller ad off=Word l ->
exists hp data n cap,heap_ptr_at caller hp /\w2n l+24<=w2n data /\builder_list_layout caller l data hp n cap width frame.
Proof.
intros M B Enter Safe Outside Directory At Mark Ad Field Slot.
destruct(account_row_entry root before caller q (proj1(path_mapped _ _ _ _ M Enter)) Safe Outside At Mark)
as(en & fin & ptr & Here & Run & Local & Eq).
unfold has_word in Ad,Local;rewrite Ad in Local;injection Local as <-.
destruct(Directory en Here)as(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away).
destruct(ensure_resident_account start en fin hp accounts key ad segments residents M B (reached_trans _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next & more & regions & Ptr & Align & Room & Ext & Sized & Index & Lists & G).
assert(Post:resident_account_lists caller regions ad)by(change(resident_account_lists(state_frame caller)regions ad);rewrite Eq;exact Lists).
assert(One:resident_account_list caller regions ad off width)by(destruct Post as(Bal & Nonce & Code);destruct Field as[(-> & ->)|(-> & ->)];assumption).
destruct(resident_list_at_use caller regions ad off width l next frame One Slot)as(data & n & cap & Before & Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop & Size & ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists next,data,n,cap;split;[change(heap_ptr_at(state_frame caller)next);rewrite Eq;exact Ptr|auto].
Qed.
End Qz14bb.

Module Qz14bc.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14b9 Qz14b2 Qz2f4 Qz320 Qz39b Qz13de.
Import Qz14ba Qz14bb.
Definition framed_directory_entry {F}(en:state 64 F) frame :=
exists hp accounts key segments residents,
heap_ptr_at en hp /\ aligned 3 hp /\ w2n hp<=w2n heap_limit /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ has_word en(strlit "addr")key /\
builder_index en hp accounts 20 24 segments(fun u=>resident_account_lists u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->Qz13de.outside_bytes x b len) /\(forall x,cells frame x ->exists b len,segments b len /\contained_word b len x).
Lemma framed_directory_readable {F}(en:state 64 F) frame:framed_directory_entry en frame ->resident_directory_entry en frame.
Proof.
intros(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage).
exists hp,accounts,key,segments,residents;exact(conj H(conj A(conj Hi(conj Lo(conj Table(conj Key(conj I(conj Bounds(conj Query(conj Fit(conj Bound Away))))))))))).
Qed.
Theorem account_setup_frame {F}(start s t:state 64 F)frame rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_bal_ensure_account)s ->
framed_directory_entry s frame ->evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M B Enter (hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage) Run a Own.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_setup_paths s t accounts key rv Ms Table Key Run)as[Fr|(entry & fin & At & Tail & Pre & K & Exit)].
- change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- destruct(builder_index_values s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) I)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun u=>resident_account_lists u residents))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Pre;exact I).
destruct(allocate_resident_account start entry fin hp accounts key rv segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low Hi) Lo Te Base K Ie Bounds Query Fit Tail)
as(_ & last & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
destruct(Coverage a Own)as(b & len & Seg & Cell);change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qz14bc.

Module Qz14bd.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz942 Qz1443 Qz1444 Qz14a4 Qz1441 Qz1433 Qzdf8 Qz13e7.
Import Qz14a5 Qz14aa Qz1429 Qz1430 Qz1428 Qz14bc Qz67b.
Definition resident_directory_state {F}(s:state 64 F)hp tab segments regions:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u regions) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall b len,regions b len ->w2n b+len<=w2n hp).


Example fresh_keeps_directory:
forallb(Qz2f5.entry_ok (strlit "bal_accounts") fresh_index_routines)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") fresh_index_routines Qz996.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz14bd.

Module Qz14be.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Definition list_zones:=word 64->account_list_kind->word 64->N->Prop.
Definition catalog_regions (records:word 64->Prop)(zones:list_zones)b len:=exists ad k,records ad /\zones ad k b len.
Record account_list_catalog {F}(s:state 64 F)(hp:word 64)(segments:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones):Prop:={
catalog_lists:forall ad,records ad ->forall k,resident_account_list s(zones ad k)ad(account_list_offset k)(account_list_width k);
catalog_records:forall ad,records ad ->covers_list_region segments ad 40;
catalog_coverage:forall ad k b len,records ad ->zones ad k b len ->covers_list_region segments b len;
catalog_record_apart:forall ad peer k b len,records ad ->records peer ->zones peer k b len ->segment_apart ad 40 b len;
catalog_lists_apart:forall ad peer k j,records ad ->records peer ->(ad<>peer \/k<>j) ->forall b len q size,zones ad k b len ->zones peer j q size ->segment_apart b len q size;
catalog_limit:forall ad k b len,records ad ->zones ad k b len ->w2n b+len<=w2n hp
}.
Lemma resident_list_enlarge {F}(s:state 64 F)(small large:word 64->N->Prop)ad off width:
(forall b len,small b len ->large b len) ->resident_account_list s small ad off width ->resident_account_list s large ad off width.
Proof.
intros Grow(l & d & n & cap & Fld & W & Used & Cap & Width & Order & Before & Span & (b & len & R & L & H) & (q & size & A & L' & H')).
exists l,d,n,cap;split;[exact Fld|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,len;exact(conj(Grow b len R)(conj L H)).
- exists q,size;exact(conj(Grow q size A)(conj L' H')).
Qed.
Theorem catalog_directory_state {F}(s:state 64 F)hp tab segments records zones:
heap_ptr_at s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->88<=w2n tab ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
builder_index s hp tab 20 24 segments(fun _ ad=>records ad) ->account_list_catalog s hp segments records zones ->
resident_directory_state s hp tab segments(catalog_regions records zones).
Proof.
intros H Name Base Bounds I [Lists RowCover Cover SeparatedRanges Pairs Limit].
split;[exact H|split;[exact Name|split;[exact Base|split;[|split;[exact Bounds|intros b len(ad & k & A & R);exact(Limit ad k b len A R)]]]]].
destruct I as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(terminal_table_mono s tab _ _ _ _ Values);intros ad Known u Same.
assert(A:records ad)by(exact(Known s ltac:(unfold builder_segments_agree;intros;reflexivity))).
assert(All:forall k,resident_account_list u(catalog_regions records zones)ad(account_list_offset k)(account_list_width k)).
{ intros k;apply(resident_list_enlarge u (zones ad k) _ ad _ _);[intros b len R;exists ad,k;auto|].
refine(resident_list_reads_frame s u _ ad k (Lists ad A k) _).
intros x [->|(b & len & R & Cell)].
- destruct(RowCover ad A)as(b & len & R & L & Upper);apply(Same b len _ R).
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);specialize(Bounds b len R);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct(Cover ad k b len A R)as(q & size & S & L & U);apply(Same q size x S);unfold contained_word in *;lia. }
exact(conj(All BalanceList)(conj(All NonceList)(All CodeList))).
Qed.
Definition catalog_directory {F}(s:state 64 F)hp tab segments records zones:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
builder_index s hp tab 20 24 segments(fun _ ad=>records ad) /\account_list_catalog s hp segments records zones.
Lemma catalog_directory_resident {F}(s:state 64 F)hp tab segments records zones:
catalog_directory s hp tab segments records zones ->resident_directory_state s hp tab segments(catalog_regions records zones).
Proof. intros(H & Name & Low & B & Index & Lists);exact(catalog_directory_state s hp tab segments records zones H Name Low B Index Lists). Qed.
Import Qz14aa.
End Qz14be.

Module Qz14bf.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Lemma catalog_read_segment {F}(s:state 64 F)hp segments records zones ad k x:
account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->account_list_reads ad k(zones ad k)x ->
exists b len,segments b len /\contained_word b len x.
Proof.
intros [_ R C _ _ _] Bounds A [->|(b & len & In & Cell)].
- destruct(R ad A)as(b & len & S & L & H);exists b,len;split;[exact S|].
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);specialize(Bounds b len S);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct(C ad k b len A In)as(q & n & S & Lo & Hi);exists q,n;split;[exact S|unfold contained_word in *;lia].
Qed.
Theorem catalog_frame {F}(s t:state 64 F)hp (stop:word 64) segments (more:word 64->N->Prop) records zones:
account_list_catalog s hp segments records zones ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
builder_segments_agree s t segments ->account_list_catalog t stop more records zones.
Proof.
intros Catalog Grow Bounds Extend Keep.
destruct Catalog as[Lists R C Apart Pairs Limit].
assert(Cover:forall b len,covers_list_region segments b len ->covers_list_region more b len)by(intros b len(q & size & S & L & H);exists q,size;auto).
constructor.
- intros ad A k;refine(resident_list_reads_frame s t (zones ad k) ad k (Lists ad A k) _).
intros x X;destruct(catalog_read_segment s hp segments records zones ad k x ltac:(constructor;assumption) Bounds A X)as(b & len & S & Cell);exact(Keep b len x S Cell).
- intros;apply Cover,R;assumption.
- intros;apply Cover;eapply C;eassumption.
- exact Apart.
- exact Pairs.
- intros ad k b len A B;specialize(Limit ad k b len A B);lia.
Qed.
End Qz14bf.

Module Qz14c0.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Theorem catalog_sibling_layout {F}(s:state 64 F)hp segments records zones ad peer k j l:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->
let frame:=sender_snapshot(account_list_reads peer j(zones peer j))(memory s) in
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap(account_list_width k)frame.
Proof.
intros Cat Bounds A P Dist Slot frame;pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
apply(resident_list_at_use s (zones ad k) ad (account_list_offset k)(account_list_width k)l hp frame (Lists ad A k) Slot).
- intros x Read;destruct(catalog_read_segment s hp segments records zones peer j x Cat Bounds P Read)as(b & len & R & C);specialize(Bounds b len R);unfold contained_word in C;lia.
- intros x Read b len R;change(account_list_reads peer j(zones peer j)x)in Read.
destruct Read as[->|(q & size & S & C)].
+ destruct(Rows peer P)as(q & size & Seg & L & H);specialize(Bounds q size Seg).
pose proof(Apart peer ad k b len P A R)as D;assert(O:account_list_offset j<=32)by(destruct j;cbn;lia).
unfold Qz13de.outside_bytes;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct D;[left|right];lia.
+ pose proof(Pairs ad peer k j A P Dist b len q size R S)as D;unfold contained_word in C;unfold Qz13de.outside_bytes;destruct D;[right|left];lia.
Qed.
End Qz14c0.

Module Qz14c1.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
Import Qz13e1.
Theorem written_builder_row_frame {F}(s t:state 64 F)width arg body l data hp count cap frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s arg=Some(ValWord l) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
(forall (writer fin:state 64 F) ptr,has_word writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n heap_limit ->evaluate(body,writer)=(Some(panSem.Return rv),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(indexed_row_tail width arg body,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id Layout Writer Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[arg;Const(n2w width);loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_upsert_slot entry z l data hp count cap width frame idx slot M H High eq_refl eq_refl eq_refl Layout Call)
as(ptr & -> & Fit & Fr).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
intros a Owned;destruct(Fr a Owned)as(Away & SameCell).
change(memory fin a=memory s a);rewrite(Writer writer fin ptr (bind_same _ _ _) Same Fit Tail a Away);exact SameCell.
Qed.
Import Qz14af Qz142c Qz142b Qz1465.
Theorem concrete_builder_row_frame {F}kind(s t:state 64 F)l data hp count cap frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
builder_list_layout s l data hp count cap (row_width kind) frame ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id V Layout Run.
refine(written_builder_row_frame s t _ _ _ l data hp count cap frame idx rv M H High Arg Id Layout _ Run).
intros writer fin ptr E Same Fit Write;destruct kind.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "post_balance") payload rv E);try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(write_code_entry writer fin ptr c len rv E);try assumption;unfold has_word;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "new_value") payload rv E);try assumption;rewrite Same by discriminate;exact V.
Qed.
End Qz14c1.

Module Qz14c2.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Theorem catalog_row_sibling {F}kind(s t:state 64 F)hp segments records zones ad peer k j l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A P Dist Slot W M H High Arg Id V Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(data & n & cap & Before & Layout).
rewrite <- W in Layout.
pose proof(concrete_builder_row_frame kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
refine(resident_list_reads_frame s t (zones peer j) peer j _ Keep);destruct Cat as [Lists Rows Cover Apart Pairs Limit];exact(Lists peer P j).
Qed.
End Qz14c2.

Module Qz14c3.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Definition replace_list_zones (zones:list_zones)(ad:word 64) k (updated:word 64->N->Prop):list_zones:=
fun p j=>if decide(p=ad /\j=k) then updated else zones p j.
Theorem catalog_update_list {F}(s t:state 64 F)hp (stop:word 64) segments (more:word 64->N->Prop) records zones ad k (updated:word 64->N->Prop):
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
(forall b len,updated b len ->zones ad k b len \/(w2n hp<=w2n b /\w2n b+len<=w2n stop /\covers_list_region more b len)) ->
resident_account_list t updated ad(account_list_offset k)(account_list_width k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->resident_account_list t(zones p j)p(account_list_offset j)(account_list_width j)) ->
account_list_catalog t stop more records (replace_list_zones zones ad k updated).
Proof.
intros [Lists Rows Cover Apart Pairs Limit] A Grow Bounds Ext Shape Live Other.
assert(RecLow:forall p,records p ->w2n p+40<=w2n hp)by(intros p R;destruct(Rows p R)as(b & n & B & L & H);specialize(Bounds b n B);lia).
assert(Inc:forall b n,covers_list_region segments b n ->covers_list_region more b n)by(intros b n(q & z & Q & L & H);exists q,z;auto).
assert(Dist:forall (p:word 64)(j:account_list_kind),~(p=ad /\j=k) ->ad<>p \/k<>j)by(intros p j N;destruct(decide(ad=p))as[->|D];[right;intro E;apply N;split;congruence|left;exact D]).
constructor.
- intros p P j;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];[exact Live|apply Other;auto].
- intros;apply Inc,Rows;assumption.
- intros p j b n P;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(_ & _ & C)];[apply Inc;exact(Cover ad k b n A Old)|exact C].
+ apply Inc;exact(Cover p j b n P S).
- intros p q j b n P Q;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(L & H & C)];[exact(Apart p ad k b n P A Old)|left;specialize(RecLow p P);lia].
+ exact(Apart p q j b n P Q S).
- intros p q i j P Q D b n c z;unfold replace_list_zones;destruct(decide(p=ad /\i=k))as[(-> & ->)|N],(decide(q=ad /\j=k))as[(-> & ->)|N'];intros X Y.
+ destruct D;congruence.
+ destruct(Shape b n X)as[B|(L & H & C)];[exact(Pairs ad q k j A Q D b n c z B Y)|right;pose proof(Limit q j c z Q Y);lia].
+ destruct(Shape c z Y)as[B|(L & H & C)];[exact(Pairs p ad i k P A D b n c z X B)|left;pose proof(Limit p i b n P X);lia].
+ exact(Pairs p q i j P Q D b n c z X Y).
- intros p j b n P;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[B|(_ & H & _)];[pose proof(Limit ad k b n A B);lia|exact H].
+ pose proof(Limit p j b n P S);lia.
Qed.
End Qz14c3.

Module Qz14c4.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14c3.
Theorem catalog_finish_write {F}(s t:state 64 F)hp (stop:word 64) segments records zones ad k updated:
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->
((updated=zones ad k /\stop=hp) \/(updated=with_builder_region(zones ad k)hp stop /\w2n hp+24<=w2n stop)) ->
resident_account_list t updated ad(account_list_offset k)(account_list_width k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->resident_account_list t(zones p j)p(account_list_offset j)(account_list_width j)) ->
exists more,(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\
account_list_catalog t stop more records (replace_list_zones zones ad k updated).
Proof.
intros Cat A G B [(-> & ->)|(-> & Size)] Live Other.
- exists segments;split;[left;reflexivity|].
eapply catalog_update_list;[exact Cat|exact A|lia|exact B|auto|intros;left;assumption|exact Live|exact Other].
- exists(with_builder_region segments hp stop);split;[right;auto|].
eapply catalog_update_list;[exact Cat|exact A|exact G|exact B|intros;left;assumption| |exact Live|exact Other].
intros b len [S|(-> & ->)];[left;exact S|right;split;[lia|split;[lia|]]].
exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qz14c4.

Module Qz14c5.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Lemma resident_slot_at_update {F}(s:state 64 F)regions ad off width l hp:
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
exists d n cap,w2n ad+40<=w2n l /\w2n l+24<=w2n d /\w2n d+cap*width<=w2n hp /\covers_list_region regions l 24 /\covers_list_region regions d(cap*width) /\
builder_list_layout s l d hp n cap width(word_points_to(ad+n2w off)%w(Word l)).
Proof.
intros(l' & d & n & cap & Slot & Words & Count & Cap & Width & Order & Before & Span & Head & Buf) Read FieldOff Regions.
rewrite Read in Slot;injection Slot as <-.
assert(Old:w2n d+cap*width<=w2n hp)by(destruct Buf as(b & len & R & _ & End);specialize(Regions b len R);lia).
set(a:=(ad+n2w off)%w);set(frame:=word_points_to a(Word l)).
assert(A:w2n a=w2n ad+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt l);lia).
assert(Layout:builder_list_layout s l d hp n cap width frame).
{ split;[exact Words|split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]].
intros x Own;change(x=a)in Own;subst x;split;[lia|split;[left;lia|]];intros i J Eq;apply(f_equal w2n)in Eq.
change(w2n a=w2n(l+n2w i)%w)in Eq;assert(Small:i<=16)by(destruct J as[<-|[<-|[<-|[]]]];lia).
rewrite(frame_slot_offset l i)in Eq by(pose proof(w2n_lt d);lia);lia. }
exists d,n,cap;exact(conj Order(conj Before(conj Old(conj Head(conj Buf Layout))))).
Qed.
End Qz14c5.

Module Qz14c6.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz1b.
Import Qz2f5 Qz942.
Definition growth_copy_names:=Eval vm_compute in call_closure 5000 [] [strlit "memcpy"].
Definition growth_copy_call f:=existsb(fun k=>bool_decide(k=f))growth_copy_names.
Example growth_copy_heap_closed:forallb(Qz2f5.entry_ok (strlit "heap_ptr")growth_copy_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem list_growth_frontier {F}(s t:state 64 F)hp count width:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w count) ->
evaluate(list_growth,s)=(None,t) ->
heap_ptr_at t(heap_next hp(n2w(width*count*2))) /\w2n hp+width*count*2<=w2n(heap_next hp(n2w(width*count*2)))<=w2n heap_limit.
Proof.
intros M H High Fit Es Cap Run;cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M H High A Run)as(b & fin & Mb & Lb & Mem & Ptr & Room & Lim & Tail & Mt & G & _);
unfold heap_ptr_at;rewrite G,(run_keeps_key _ _ growth_copy_heap_closed (tail,b) (proj1 Mb) eq_refl _ _ Tail);rewrite w2n_n2w,N.mod_small in Room by exact Fit;auto end.
Qed.
End Qz14c6.

Module Qz14c7.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz14c6 Qz2f5.
Theorem pushed_list_frontier {F}(s t:state 64 F)l hp count cap width rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->cap<dimword 64 ->count<=cap ->width*cap*2<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->gas_cell s l 8=Word(n2w count) ->gas_cell s l 16=Word(n2w cap) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let stop:=if spare then hp else heap_next hp(n2w(width*cap*2)) in
heap_ptr_at t stop /\w2n hp+(if spare then 0 else width*cap*2)<=w2n stop<=w2n heap_limit.
Proof.
intros M H Lim Fit Counts Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(c:=n2w cap:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")c /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
assert(Mg:mapped g)by(eapply mapped_preserved;[exact Guard|exact M]).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(GuardTest:(n<+c)%w=(count<?cap))by(unfold n,c;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity).
rewrite GuardTest in Guard;cbn zeta.
lazymatch type of Tail with evaluate(?p,g)=_=>assert(HeapTail:forall stop,heap_ptr_at g stop ->heap_ptr_at last stop)
by(intros stop P;unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,g) (proj1 Mg) eq_refl _ _ Tail);exact P) end.
destruct(count<?cap)eqn:Spare;cbn iota in Guard.
- change(evaluate(Skip,entry)=(None,g))in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
split;[apply HeapTail;exact H|lia].
- apply N.ltb_ge in Spare;assert(count=cap)by lia;subst count.
destruct(list_growth_frontier entry g hp cap width M H Lim Room Se Ce Guard)as(P & Span);split;[apply HeapTail;exact P|exact Span].
Qed.
End Qz14c7.

Module Qz14c8.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz14ab Qz13e0.
Import Qz14c7 Qz14c6 Qz2f5.
Definition pushed_end (hp:word 64)(count cap width:N):=if count<?cap then hp else heap_next hp(n2w(width*cap*2)).
Theorem appended_index_frontier {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
heap_ptr_at t(pushed_end hp count cap width) /\w2n hp+(if count<?cap then 0 else width*cap*2)<=w2n(pushed_end hp count cap width)<=w2n heap_limit.
Proof.
intros M H High L W ((D & Nn & K) & Count & Cap & Width & Span & Apart) E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
destruct(pushed_list_frontier entry z l hp count cap width slot M H High (proj1 Fit) Count (proj2 Fit) eq_refl eq_refl Nn K Call)as(Ptr & Room).
split;[|exact Room];change(heap_ptr_at last(pushed_end hp count cap width)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,en) (proj1(mapped_preserved _ _ _ _ Call M)) eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qz14c8.

Module Qz14c9.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e0 Qz885.
Import Qz14ac.
Import Qz14c8.
Theorem upsert_storage_extent {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n data+cap*width<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base used slots,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\w2n l+24<=w2n base /\w2n base+slots*width<=w2n stop /\
((base=data /\slots=cap /\stop=hp) \/(base=hp /\slots=cap*2 /\stop=heap_next hp(n2w(width*cap*2)))) /\
(used=count \/used=count+1) /\builder_list_layout t l base stop used slots width frame.
Proof.
intros M H High L W Id BelowL OldSpan Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
exists hp,data,count,cap;split;[change(heap_ptr_at(state_frame z)hp);rewrite Fr;exact H|split;[lia|split;[exact BelowL|split;[exact OldSpan|split;[left;auto|split;[now left|]]]]]].
change(builder_list_layout(state_frame z)l data hp count cap width frame);rewrite Fr;exact Layout.
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
pose proof(mapped_preserved _ _ _ _ R M)as Mq.
destruct(appended_index_layout q z l data hp count cap width frame idx rv Mq Hq High Lq Wq Iq BelowL ltac:(nia) Aq Final)as(_ & Below & Post).
destruct(appended_index_frontier q z l data hp count cap width frame rv Mq Hq High Lq Wq Aq Final)as(Ptr & Room).
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,data,(count+1),cap;split;[exact Ptr|split;[lia|split;[exact Below|split;[exact OldSpan|split;[left;auto|split;[now right|exact(Post hp(N.le_refl _))]]]]]].
+ exists(heap_next hp(n2w(width*cap*2))),hp,(count+1),(cap*2);split;[exact Ptr|split;[nia|split;[exact Below|split;[nia|split;[right;auto|split;[now right|apply Post;nia]]]]]].
Qed.
End Qz14c9.

Module Qz14ca.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz14c5 Qz14ad Qz14c9 Qz13e1.
Theorem resident_list_upsert {F}(s t:state 64 F)regions ad off width l hp idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr stop more,rv=ValWord ptr /\w2n l+24<=w2n ptr /\w2n ptr+width<=w2n heap_limit /\gas_cell t ad off=Word l /\heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+2*width<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\resident_account_list t more ad off width.
Proof.
intros M H High L W I Resident Read FieldOff Regions Run.
destruct(resident_slot_at_update s regions ad off width l hp Resident Read FieldOff Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=word_points_to a(Word l))in *.
destruct(builder_upsert_slot s t l d hp n cap width frame idx rv M H High L W I Layout Run)as(ptr & Rv & End & Keep).
assert(Value:gas_cell t ad off=Word l)by(change(memory t a=Word l);rewrite(proj2(Keep a eq_refl));exact Read).
destruct(builder_upsert_layout s t l d hp n cap width frame idx rv M H High L W I Before ltac:(pose proof(proj1(proj2 Layout));nia) Layout Run)
as(p & base0 & used0 & cap0 & Rv' & Lower & Start & _);rewrite Rv in Rv';injection Rv' as <-.
assert(Above:w2n l+24<=w2n ptr)by lia.
destruct(upsert_storage_extent s t l d hp n cap width frame idx rv M H High L W I Before Old Layout Run)
as(stop & base & used & slots & Ptr & Grow & Below & Fit & Shape & Change & Layout').
destruct Layout' as(Words' & Count' & Cap' & Width' & Span' & _).
destruct Shape as[(-> & -> & ->)|(-> & -> & Size)].
- exists ptr,hp,regions;split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[left;auto|split;[exact Regions|]]]].
exists l,d,used,cap;auto 12.
- exists ptr,stop,(with_builder_region regions hp stop);split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[right;split;[reflexivity|pose proof(proj1(proj2(proj2 Layout)));nia]|split]]].
+ intros b len [R|(-> & ->)];[specialize(Regions b len R)|];lia.
+ exists l,hp,used,(cap*2);split;[exact Value|split;[exact Words'|split;[exact Count'|split;[exact Cap'|split;[exact Width'|split;[exact Order|split;[exact Below|split;[exact Span'|split]]]]]]]].
* destruct Head as(b & len & R & Low & HeadEnd);exists b,len;split;[left;exact R|auto].
* exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qz14ca.

Module Qz14cb.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Import Qz14af Qz14ae Qz1430 Qz14ca Qz2f5 Qz14c6 Qz1429 Qz1465.
Theorem written_resident_account_row {F}kind(s t:state 64 F)regions ad off l hp idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
resident_account_list s regions ad off(row_width kind) ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\gas_cell t ad off=Word l /\resident_account_list t more ad off(row_width kind).
Proof.
intros M H High Arg Id V Resident Cell Off Regions Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[row_list kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(resident_list_upsert entry z regions ad off (row_width kind) l hp idx slot M H High eq_refl eq_refl eq_refl Resident Cell Off Regions Call)
as(ptr & stop & more & -> & Lower & Fit & Field & Ptr & Grow & Shape & Bounded & Live).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Keep:forall a,outside_bytes a ptr(row_width kind) ->memory fin a=memory writer a).
{ destruct kind.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "post_balance") payload rv (bind_same _ _ _));try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(write_code_entry writer fin ptr c len rv (bind_same _ _ _));try assumption;unfold has_word;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "new_value") payload rv (bind_same _ _ _));try assumption;rewrite Same by discriminate;exact V. }
assert(Key:keeps_key(strlit "heap_ptr")growth_copy_call(row_fields kind)=true)by(destruct kind;reflexivity).
assert(P:heap_ptr_at fin stop)by(unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (_,writer) (proj1(mapped_preserved _ _ _ _ Call M)) Key _ _ Tail);exact Ptr).
destruct Live as(l' & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf);rewrite Field in Slot;injection Slot as <-.
assert(Ct:gas_cell fin ad off=Word l).
{ unfold gas_cell;rewrite Keep;[exact Field|left;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia]. }
assert(Header:forall i,i<=16 ->gas_cell fin l i=gas_cell z l i).
{ intros i Bound;unfold gas_cell;rewrite Keep;[reflexivity|left;rewrite frame_slot_offset by(pose proof(w2n_lt d);lia);lia]. }
exists stop,more;split;[exact P|split;[exact Grow|split;[destruct Shape as[S|(S & G)];[left;exact S|right;split;[exact S|destruct kind;cbn in G;lia]]|split;[exact Bounded|split;[exact Ct|]]]]].
exists l,d,n,cap;split;[exact Ct|split;[change(vector_words fin l d n cap);unfold vector_words;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
End Qz14cb.

Module Qz14cc.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz13db.
Theorem catalog_remove_sibling {F}(s t:state 64 F)hp segments records zones ad peer k j l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A P Dist Slot C L W Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
refine(resident_list_reads_frame s t (zones peer j) peer j _ _).
- destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer P j).
- intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:account_list_width k+32<dimword 64 /\w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(builder_remove_list_frame s t l d n (account_list_width k) rv C L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End Qz14cc.

Module Qz14cd.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qzdb Qz7f Qz13db.
Theorem remove_match_count {F}(s t:state 64 F) l data i n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(remove_match,s)=(Some(panSem.Return ret),t) ->
gas_cell t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L P I Nn W Less Pos Small Fit E.
destruct(returning_sequence shuffle_last _ s t ret eq_refl E)as(u & Move & Tail).
destruct(shuffle_last_frame s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(returning_sequence shorten_list _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u remove_last=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold remove_last;cbn [eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(stored_word u z _ _ _ _ A V Store)as(_ & Updated & _).
rewrite <-n2w_sub in Updated by lia;exact Updated.
Qed.
Theorem remove_loop_count {F}(l data:word 64)n width:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
forall i(s t:state 64 F)r,i<=n ->code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(While remove_guard remove_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->gas_cell t l 8=match r with None=>gas_cell s l 8|_=>panSem.Word(n2w(n-1))end.
Proof.
intros Pos Small Fit i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(remove_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(remove_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;exact(remove_match_count (dec_clock s)u l data i n width _ C L P Id Nn W Lt Pos Small Fit Case).
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qz14cd.

Module Qz14ce.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz4b Qz162 Qzdb Qz7f Qz13db Qz14cd Qz13de Qz10a8 Qz39b Qz63.
Theorem builder_remove_occupancy {F}(s t:state 64 F)l data n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
gas_cell t l 8=panSem.Word(n2w n) \/gas_cell t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L W D Nn Pos Small Fit E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w n) count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard remove_step)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard remove_step,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->gas_cell u l 8=match r with None=>gas_cell s l 8|_=>panSem.Word(n2w(n-1))end).
{ intros q r Run Flow;apply(remove_loop_count l data n width Pos Small Fit 0 start q r ltac:(lia) C);try assumption;
unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard remove_step,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;right;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;left;change(gas_cell q l 8=panSem.Word(n2w n));rewrite(H q _ R (or_introl eq_refl));exact Nn.
Qed.
Theorem removed_builder_layout {F}(s t:state 64 F)l data hp count cap width frame rv:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
w2n l+24<=w2n data ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
exists used,(used=count \/used=count-1) /\builder_list_layout t l data hp used cap width frame.
Proof.
intros C L W Below ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run.
assert(Small:width+32<dimword 64 /\w2n data+count*width<=dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
pose proof(builder_remove_list_frame s t l data count width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run)as Keep.
assert(Header:forall off,off=0 \/off=16 ->gas_cell t l off=gas_cell s l off).
{ intros off [->| ->];unfold gas_cell;apply Keep;try(intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate);left;rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
destruct(builder_remove_occupancy s t l data count width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run)as[H|H];
[exists count|exists(count-1)];split;try solve[auto];split.
all:try(unfold vector_words;rewrite(Header 0 (or_introl eq_refl)),(Header 16 (or_intror eq_refl));exact(conj D(conj H K))).
all:split;[lia|exact(conj Cap(conj Width(conj Span Apart)))].
Qed.
End Qz14ce.

Module Qz14cf.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz14c5 Qz14ce Qz13db.
Theorem resident_list_remove {F}(s t:state 64 F)regions ad off width l(hp:word 64) rv:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
resident_account_list t regions ad off width.
Proof.
intros C L W Resident Read Off Regions Run.
destruct(resident_slot_at_update s regions ad off width l hp Resident Read Off Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=word_points_to a(Word l))in *.
destruct(removed_builder_layout s t l d hp n cap width frame rv C L W Before Layout Run)as(used & Count & (Words & Size & Cap & Width & Span & _)).
destruct Layout as((D & Nn & K) & Used & _ & _ & _ & Apart).
destruct(Apart a eq_refl)as(_ & Away & Different).
assert(Small:width+32<dimword 64 /\w2n d+n*width<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
pose proof(builder_remove_list_frame s t l d n width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto)) ltac:(destruct Away;[left;assumption|right;nia]))as Keep.
exists l,d,used,cap;split;[change(memory t a=Word l);rewrite Keep;exact Read|exact(conj Words(conj Size(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))].
Qed.
End Qz14cf.

Module Qz14d0.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14cc Qz14cf.
Theorem catalog_remove_update {F}(s t:state 64 F)hp segments records zones ad k l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
account_list_catalog t hp segments records zones.
Proof.
intros Cat B A Slot C L W Run;pose proof Cat as [Lists Rows Cover Apart Pairs Limit];constructor;try assumption.
intros peer P j;destruct(decide(ad=peer))as[<-|D],(decide(k=j))as[<-|J].
- apply(resident_list_remove s t (zones ad k) ad (account_list_offset k)(account_list_width k) l hp rv C L W (Lists ad A k) Slot ltac:(destruct k;cbn;lia)(fun b len Own=>Limit ad k b len A Own) Run).
- exact(catalog_remove_sibling s t hp segments records zones ad ad k j l rv Cat B A P (or_intror J) Slot C L W Run).
- exact(catalog_remove_sibling s t hp segments records zones ad peer k k l rv Cat B A P (or_introl D) Slot C L W Run).
- exact(catalog_remove_sibling s t hp segments records zones ad peer k j l rv Cat B A P (or_introl D) Slot C L W Run).
Qed.
End Qz14d0.

Module Qz14d1.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz1429 Qz69e Qz1428 Qz6b0 Qz13de.
Definition outside_directory_segments (segments:word 64->N->Prop) (hp x:word 64):=
w2n x+8<=w2n hp /\forall b len,segments b len ->Qz13de.outside_bytes x b len.
Theorem constant_directory_frame {F}(s t:state 64 F) heap stop tab size stride lanes segments more (records:word 64->Prop):
builder_index s heap tab size stride segments (fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(more=segments \/more=with_builder_region segments heap stop) ->
(forall x,outside_directory_segments segments heap x ->memory t x=memory s x) ->
builder_index t stop tab size stride more (fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Sep b len a Seg C;apply Same;split.
- pose proof(Qz1429.table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);unfold contained_word in C;lia.
- intros q n Q;destruct(Sep q n Q)as(T & K & Nn & O);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold contained_word in C;unfold Qz13de.outside_bytes;[destruct T|destruct K|destruct Nn|destruct O];first [left;lia|right;lia]. }
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments (fun _ p=>records p) v ->framed_builder_value t more (fun _ p=>records p) v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
unfold gas_cell;apply(Cell ks ns ord _ _ Layout End Sep tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;destruct Layout as((Nf & Nr & _) & Kf & Kr & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
exact(Cell ks ns ord pos (2*half) Layout End Sep). }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos (2*half) Layout End Sep ns ((2*half+1)*32) _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.
End Qz14d1.

Module Qz14d2.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14d1.
Theorem catalog_directory_list_layout {F}(s:state 64 F)hp segments records zones ad k l:
account_list_catalog s hp segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
let frame:=sender_snapshot(outside_directory_segments segments hp)(memory s) in
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap(account_list_width k)frame.
Proof.
intros [Lists Rows Cover Apart Pairs Limit] A Slot frame.
apply(resident_list_at_use s (zones ad k) ad (account_list_offset k)(account_list_width k)l hp frame (Lists ad A k) Slot).
- intros a [Bound _];exact Bound.
- intros a [_ Outside] b len Z;destruct(Cover ad k b len A Z)as(q & n & Q & L & H).
specialize(Outside q n Q);unfold Qz13de.outside_bytes in *;destruct Outside;[left|right];lia.
Qed.
End Qz14d2.

Module Qz14d3.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14cc Qz14cf.
Import Qz14d0 Qz14d2 Qz14d1 Qz13db.
Theorem directory_remove_update {F}(s t:state 64 F)hp segments records zones tab ad k l rv:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->
mapped s ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
builder_index t hp tab 20 24 segments(fun _ p=>records p) /\account_list_catalog t hp segments records zones.
Proof.
intros Index Cat B A Slot M L W Run;split;[|exact(catalog_remove_update s t hp segments records zones ad k l rv Cat B A Slot (proj1 M) L W Run)].
destruct(catalog_directory_list_layout s hp segments records zones ad k l Cat A Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
eapply(constant_directory_frame s t hp hp tab 20 24 3 segments segments records Index (N.le_refl _));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|left;reflexivity|].
intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:account_list_width k+32<dimword 64 /\w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(builder_remove_list_frame s t l d n (account_list_width k) rv (proj1 M) L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End Qz14d3.

Module Qz14d4.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Definition added_record (records:word 64->Prop)(ad p:word 64):=p=ad \/records p.
Definition added_zones (zones:list_zones)(ad:word 64)(fresh:account_list_kind->word 64->N->Prop):list_zones:=
fun p k=>if decide(p=ad) then fresh k else zones p k.
Theorem catalog_add_account {F}(s:state 64 F)ad stop segments records zones fresh:
account_list_catalog s ad segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n ad) ->
w2n ad+40<=w2n stop ->
(forall k,resident_account_list s(fresh k)ad(account_list_offset k)(account_list_width k)) ->
(forall k b len,fresh k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) ->
(forall k j,k<>j ->forall b len q size,fresh k b len ->fresh j q size ->segment_apart b len q size) ->
account_list_catalog s stop(with_builder_region segments ad stop)(added_record records ad)(added_zones zones ad fresh).
Proof.
intros [Lists RecordCover Cover Apart Pairs Limit] Bounds Room New NewBounds NewPairs.
assert(RecLow:forall p,records p ->w2n p+40<=w2n ad).
{ intros p P;destruct(RecordCover p P)as(b & len & R & L & H);specialize(Bounds b len R);lia. }
assert(Inside:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->covers_list_region(with_builder_region segments ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
assert(OldCover:forall b len,covers_list_region segments b len ->covers_list_region(with_builder_region segments ad stop)b len).
{ intros b len(q & size & R & L & H);exists q,size;split;[left;exact R|auto]. }
assert(Old:forall p,added_record records ad p ->p<>ad ->records p)by(intros p [->|R] N;congruence).
constructor.
- intros p In k;unfold added_zones;destruct(decide(p=ad))as[->|N];[apply New|apply Lists;auto].
- intros p [->|R];[apply Inside;lia|apply OldCover,RecordCover;exact R].
- intros p k b len In;unfold added_zones;destruct(decide(p=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);apply Inside;lia.
+ apply OldCover;exact(Cover p k b len (Old p In N) S).
- intros p q k b len P Q;unfold added_zones;destruct(decide(q=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);destruct P as[->|P];[left;lia|specialize(RecLow p P);left;lia].
+ specialize(Old q Q N)as A;destruct P as[->|P];[specialize(Limit q k b len A S);right;lia|exact(Apart p q k b len P A S)].
- intros p q k j P Q Different b len c size;unfold added_zones;destruct(decide(p=ad))as[->|N],(decide(q=ad))as[->|N'];intros X Y.
+ apply(NewPairs k j ltac:(tauto) b len c size X Y).
+ specialize(NewBounds k b len X);pose proof(Limit q j c size (Old q Q N') Y);right;lia.
+ specialize(NewBounds j c size Y);pose proof(Limit p k b len (Old p P N) X);left;lia.
+ exact(Pairs p q k j (Old p P N)(Old q Q N') Different b len c size X Y).
- intros p k b len P;unfold added_zones;destruct(decide(p=ad))as[->|N];intro S.
+ exact(proj2(NewBounds k b len S)).
+ pose proof(Limit p k b len (Old p P N) S);lia.
Qed.
End Qz14d4.

Module Qz14d5.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14c3 Qz14d4.
Definition catalog_region_transition (hp:word 64)(old new:word 64->N->Prop):=
forall b len,new b len ->old b len \/w2n hp<=w2n b.
Lemma region_transition_trans hp (mid:word 64) old next final:
w2n hp<=w2n mid ->catalog_region_transition hp old next ->catalog_region_transition mid next final ->catalog_region_transition hp old final.
Proof. intros G A B b len F;destruct(B b len F)as[X|L];[exact(A b len X)|right;lia]. Qed.


Lemma region_transition_update (hp stop:word 64) records (zones:list_zones) ad k (updated:word 64->N->Prop):
(updated=zones ad k \/updated=with_builder_region(zones ad k)hp stop) ->
catalog_region_transition hp(catalog_regions records zones)(catalog_regions records(replace_list_zones zones ad k updated)).
Proof.
intros Shape b len(p & j & P & S);unfold replace_list_zones in S;destruct(decide _)as[(-> & ->)|N].
- destruct Shape as[->| ->];[left;exists ad,k;auto|];destruct S as[S|(-> & ->)];[left;exists ad,k;auto|right;lia].
- left;exists p,j;auto.
Qed.
Lemma region_transition_new_record (hp:word 64) records zones (fresh:account_list_kind->word 64->N->Prop):
(forall k b len,fresh k b len ->w2n hp<=w2n b) ->
catalog_region_transition hp(catalog_regions records zones)(catalog_regions(added_record records hp)(added_zones zones hp fresh)).
Proof.
intros Low b len(p & k & A & S);unfold added_zones in S;destruct(decide(p=hp))as[->|N];[right;exact(Low k b len S)|].
left;exists p,k;destruct A as[Eq|A];[contradiction|auto].
Qed.
Definition directory_growth (hp:word 64)(segments:word 64->N->Prop) records zones (more:word 64->N->Prop) rs zs:=
(forall b len,segments b len ->more b len) /\(forall p,rs p ->records p \/w2n hp<=w2n p) /\catalog_region_transition hp(catalog_regions records zones)(catalog_regions rs zs).
Lemma directory_growth_refl hp segments records zones:directory_growth hp segments records zones segments records zones.
Proof. split;[auto|split;[auto|intros b len R;left;exact R]]. Qed.
Lemma directory_growth_trans hp (mid:word 64) seg records zones next rs zs more final fs:
w2n hp<=w2n mid ->directory_growth hp seg records zones next rs zs ->directory_growth mid next rs zs more final fs ->
directory_growth hp seg records zones more final fs.
Proof. intros G [E [R P]] [E' [R' P']];split;[auto|split;[|exact(region_transition_trans hp mid _ _ _ G P P')]].
intros p F;destruct(R' p F)as[X|L];[exact(R p X)|right;lia]. Qed.
End Qz14d5.

Module Qz14d6.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d5.
Theorem catalog_row_update {F}kind(s t:state 64 F)hp segments records zones ad k l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot W M H High Arg Id V Run.
pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
pose proof(Lists ad A k)as Live;rewrite <- W in Live.
destruct(written_resident_account_row kind s t (zones ad k) ad (account_list_offset k) l hp idx rv M H High Arg Id V Live Slot ltac:(destruct k;cbn;lia) (fun b len Own=>Limit ad k b len A Own) Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
rewrite W in Post.
destruct(catalog_finish_write s t hp stop segments records zones ad k updated Cat A (proj1 Grow) B Shape Post
(fun peer j Reg Dist=>catalog_row_sibling kind s t hp segments records zones ad peer k j l idx rv Cat B A Reg Dist Slot W M H High Arg Id V Run))
as(more & Same & Final).
exists stop,more,(replace_list_zones zones ad k updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(region_transition_update hp stop records zones ad k updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End Qz14d6.

Module Qz14d7.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d6 Qz14d2 Qz14d1.
Import Qz14d5.
Theorem directory_row_update {F}kind(s t:state 64 F)hp segments records zones tab ad k l idx rv:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\builder_index t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot W M H High Arg Id V Run.
destruct(catalog_row_update kind s t hp segments records zones ad k l idx rv Cat B A Slot W M H High Arg Id V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(catalog_directory_list_layout s hp segments records zones ad k l Cat A Slot)as(data & n & cap & Before & Layout);rewrite <-W in Layout.
pose proof(concrete_builder_row_frame kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(constant_directory_frame s t hp stop tab 20 24 3 segments more records Index (proj1 Grow));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End Qz14d7.

Module Qz14d8.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz14ab Qz142e.
Lemma nonce_appended_layout {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap 16 frame ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
w2n l+24<=w2n base /\forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later (count+1) slots 16 frame.
Proof.
intros M H High L BelowD BelowH Layout Id Value Run;cbn zeta.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(pushed_builder_layout entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w 16)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(returning_sequence (Store(loc "e")(loc "idx")) _ _ _ _ eq_refl Tail)as(u & Put & Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(apply bind_same).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:has_word writer(strlit "new_nonce")val)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
assert(Su:has_word u(strlit "e")ptr)by(unfold has_word;rewrite LU;exact S).
assert(Vu:has_word u(strlit "new_nonce")val)by(unfold has_word;rewrite LU;exact Nv).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & PutN & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(stored_word u v _ (loc "new_nonce") _ _ (increment_eval u _ _ (n2w 8) Su) Vu PutN)as(_ & _ & CellsN).
split;[exact Below|intros later HighLater].
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*16)by(unfold ptr;rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
assert(Header:forall off,off<=16 ->gas_cell t l off=gas_cell z l off).
{ intros off Bound;unfold gas_cell;rewrite(f_equal(fun x=>memory x (l+n2w off)%w)End:memory t _=memory v _),CellsN,Cells;[reflexivity| |];
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap_limit);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))];unfold vector_words;rewrite !Header by lia;exact Words.
Qed.
End Qz14d8.

Module Qz14d9.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz14ab Qz142e.
Import Qz14c7 Qz14c8 Qz2f5 Qz14c6.
Lemma nonce_append_frontier {F}(s t:state 64 F)l data hp count cap frame ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
builder_list_layout s l data hp count cap 16 frame ->evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t(pushed_end hp count cap 16) /\w2n hp+(if count<?cap then 0 else 16*cap*2)<=w2n(pushed_end hp count cap 16)<=w2n heap_limit.
Proof.
intros M H High L ((D & Nn & K) & Count & Cap & Width & Span & Apart) Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\16*cap*2<dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_list_frontier entry z l hp count cap 16 slot M H High (proj1 Fit) Count (proj2 Fit) eq_refl eq_refl Nn K Get)as(Ptr & Room).
split;[|exact Room];change(heap_ptr_at(state_frame t)(pushed_end hp count cap 16));rewrite End;change(heap_ptr_at last(pushed_end hp count cap 16)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,en) (proj1(mapped_preserved _ _ _ _ Get M)) eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qz14d9.

Module Qz14da.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz142d Qz142e Qz2ff Qz47b Qz7f Qzdb Qz29e Qz29f Qz384 Qz3e Qz50.
Import Qz14d8 Qz142f.
Import Qz1430 Qz14c5 Qz14d9 Qz14c8 Qz14c6 Qz2f5 Qz1429.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz1431 Qz14be Qz1432.
Theorem catalog_nonce_sibling {F}(s t:state 64 F)hp segments records zones ad peer j l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/NonceList<>j) ->gas_cell s ad 24=Word l ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A Reg Dist Slot M H High L Id Value Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer NonceList j l Cat Bounds A Reg Dist Slot)as(data & count & cap & BeforeData & Layout).
set(frame:=sender_snapshot(account_list_reads peer j(zones peer j))(memory s))in *.
change(builder_list_layout s l data hp count cap 16 frame)in Layout.
refine(resident_list_reads_frame s t (zones peer j) peer j _ _);[destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer Reg j)|].
intros a Owned;change(cells frame a)in Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold Qz13de.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq Layq Iq Vq Final a Owned).
change(memory(state_frame q)a=memory s a);rewrite Same;reflexivity.
Qed.
End Qz14da.

Module Qz14db.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz142d Qz142e Qz2ff Qz47b Qz7f Qzdb Qz29e Qz29f Qz384 Qz3e Qz50.
Import Qz14d8 Qz142f.
Import Qz1430 Qz14c5 Qz14d9 Qz14c8 Qz14c6 Qz2f5 Qz1429.
Theorem written_resident_nonce {F}(s t:state 64 F)regions ad l hp idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
resident_account_list s regions ad 24 16 ->gas_cell s ad 24=Word l ->(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\gas_cell t ad 24=Word l /\resident_account_list t more ad 24 16.
Proof.
intros M H High L Id Value Resident Cell Regions Run.
destruct(resident_slot_at_update s regions ad 24 16 l hp Resident Cell ltac:(lia) Regions)as(data & count & cap & Order & BeforeData & Old & Head & Buf & Layout).
set(a:=(ad+n2w 24)%w)in *;set(frame:=word_points_to a(Word l))in *.
assert(BeforeHeap:w2n l+24<=w2n hp)by lia.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
assert(Header:forall off,off<=16 ->gas_cell z l off=gas_cell s l off).
{ intros off Bound;refine(nonce_loop_frame data count val (l+n2w off)%w ltac:(pose proof(w2n_lt heap_limit);lia) _ 0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
left;rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
assert(Field:gas_cell z ad 24=Word l).
{ change(memory z a=Word l);rewrite(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(left;unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia) 0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl)));exact Cell. }
assert(Ptr:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (While remove_guard nonce_step,scan) (proj1 M) eq_refl _ _ R);exact H).
exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
exists l,data,count,cap;split;[exact Field|split;[change(vector_words z l data count cap);unfold vector_words;rewrite !Header by lia;exact(proj1 Layout)|]].
exact(conj Size(conj Cap(conj Width(conj Order(conj BeforeData(conj Span(conj Head Buf))))))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
destruct(nonce_appended_layout q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq BeforeData BeforeHeap Layq Iq Vq Final)as(Below & Post).
pose proof(mapped_preserved _ scan _ _ R M)as Mq.
destruct(nonce_append_frontier q z l data hp count cap frame ret Mq Hq High Lq Layq Final)as(Ptr & Room).
assert(Field:gas_cell z ad 24=Word l).
{ change(memory z a=Word l);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret Mq Hq High Lq Layq Iq Vq Final a eq_refl).
change(memory(state_frame q)a=Word l);rewrite Same;exact Cell. }
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
destruct(Post hp(N.le_refl _))as(Words & NewCount & _);exists l,data,(count+1),cap;split;[exact Field|exact(conj Words(conj NewCount(conj Cap(conj Width(conj Order(conj Below(conj Span(conj Head Buf))))))))].
+ set(stop:=heap_next hp(n2w(16*cap*2)))in *;exists stop,(with_builder_region regions hp stop);split;[exact Ptr|split;[lia|split;[right;split;[reflexivity|lia]|split]]].
* intros b len [S|(-> & ->)];[specialize(Regions b len S)|];lia.
* split;[exact Field|]. destruct(Post stop ltac:(lia))as(Words & NewCount & NewCap & _ & NewSpan & _).
exists l,hp,(count+1),(cap*2);split;[exact Field|split;[exact Words|split;[exact NewCount|split;[exact NewCap|split;[exact Width|split;[exact Order|split;[exact Below|split;[exact NewSpan|split]]]]]]]].
-- destruct Head as(b & len & Rb & Low & End);exists b,len;split;[left;exact Rb|auto].
-- exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qz14db.

Module Qz14dc.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz142d Qz142e Qz2ff Qz47b Qz7f Qzdb Qz29e Qz29f Qz384 Qz3e Qz50.
Import Qz14d8 Qz142f.
Import Qz1430 Qz14c5 Qz14d9 Qz14c8 Qz14c6 Qz2f5 Qz1429.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz1431 Qz14be Qz1432.
Import Qz14da Qz14c4 Qz14c3 Qz14db.
Import Qz14d5.
Theorem catalog_nonce_update {F}(s t:state 64 F)hp segments records zones ad l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad 24=Word l ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot M H High L I V Run.
pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
destruct(written_resident_nonce s t (zones ad NonceList) ad l hp idx val ret M H High L I V (Lists ad A NonceList) Slot (fun b len Own=>Limit ad NonceList b len A Own) Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
destruct(catalog_finish_write s t hp stop segments records zones ad NonceList updated Cat A (proj1 Grow) B Shape Post
(fun peer j Reg Dist=>catalog_nonce_sibling s t hp segments records zones ad peer j l idx val ret Cat B A Reg Dist Slot M H High L I V Run))
as(more & Same & Final).
exists stop,more,(replace_list_zones zones ad NonceList updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(region_transition_update hp stop records zones ad NonceList updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End Qz14dc.

Module Qz14dd.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz142d Qz142e Qz2ff Qz47b Qz7f Qzdb Qz29e Qz29f Qz384 Qz3e Qz50.
Import Qz14d8 Qz142f.
Import Qz1430 Qz14c5 Qz14d9 Qz14c8 Qz14c6 Qz2f5 Qz1429.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz1431 Qz14be Qz1432.
Theorem nonce_count_frame {F}(s t:state 64 F)hp l idx val ret data count cap frame:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
builder_list_layout s l data hp count cap 16 frame ->evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Id Value Layout Run a Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold Qz13de.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq Layq Iq Vq Final a Owned).
change(memory(state_frame q)a=memory s a);rewrite Same;reflexivity.
Qed.
End Qz14dd.

Module Qz14de.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import list.
Import Qz142b Qz4eb Qzddd.
Import Qz142c.
Import Qz159.
Import Qz142d Qz142e Qz2ff Qz47b Qz7f Qzdb Qz29e Qz29f Qz384 Qz3e Qz50.
Import Qz14d8 Qz142f.
Import Qz1430 Qz14c5 Qz14d9 Qz14c8 Qz14c6 Qz2f5 Qz1429.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz1431 Qz14be Qz1432.
Import Qz14da Qz14c4 Qz14c3 Qz14db.
Import Qz14dc Qz14d2 Qz14dd Qz14d1 Qz1428.
Import Qz14d5.
Theorem directory_nonce_update {F}(s t:state 64 F)hp segments records zones tab ad l idx val ret:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad 24=Word l ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\builder_index t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot M H High L I V Run.
destruct(catalog_nonce_update s t hp segments records zones ad l idx val ret Cat B A Slot M H High L I V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(catalog_directory_list_layout s hp segments records zones ad NonceList l Cat A Slot)as(data & n & cap & Before & Layout).
pose proof(nonce_count_frame s t hp l idx val ret data n cap _ M H High L I V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(constant_directory_frame s t hp stop tab 20 24 3 segments more records Index (proj1 Grow));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End Qz14de.

Module Qz14df.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Lemma repack_catalog_directory {F}(s t:state 64 F)hp (stop:word 64) tab segments more records oldzones newzones:
catalog_directory s hp tab segments records oldzones ->heap_ptr_at t stop ->88<=w2n hp ->w2n hp<=w2n stop ->
(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
builder_index t stop tab 20 24 more(fun _ p=>records p) ->account_list_catalog t stop more records newzones ->
catalog_directory t stop tab more records newzones.
Proof.
intros(_ & Name & Floor & Bounds & _ & _) H Lower G Shape Tab Index Cat;split;[exact H|split;[rewrite Tab;exact Name|split;[exact Floor|split;[|auto]]]].
intros b len Seg;destruct Shape as[->|(-> & Room)];[specialize(Bounds b len Seg);lia|].
destruct Seg as[S|(-> & ->)];[specialize(Bounds b len S);lia|].
lia.
Qed.
End Qz14df.

Module Qz14e0.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz2ff Qz1429 Qz14a6 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz1430.
Import Qz1431 Qz14be Qz14bf Qz14d4 Qz1428 Qz69c.
Import Qz14d5.
Theorem fill_catalog_account {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(ensure_account_publish_frame s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(publish_table_key caller fin rv (proj1 Mc) Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Ms) Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(extend_builder_index s caller ad stop accounts 20 24 3 segments (fun _ p=>records p) In ltac:(lia) Dom (reached_byte_order _ _ _ _ At) eq_refl (or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own))) Before)as Index.
pose proof(fresh_private_account_lists caller (n2w 0) ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop (New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia)) ltac:(lia) L1 D1 L2 D2 L3 (proj1 D3))as(Lists & Range & Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(catalog_frame s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S) _).
intros b len x Own Cell;apply Before;unfold contained_word in Cell;specialize(Bounds b len Own);lia. }
pose proof(catalog_add_account caller ad stop segments records zones _ OldLists (fun b len Own=>proj2(proj2(Bounds b len Own))) ltac:(lia) Lists Range Apart)as Added.
assert(Wider:builder_index caller stop accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p)).
{ destruct Index as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(terminal_table_mono caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,with_builder_region segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len [B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(publish_account_property_frame caller fin ad stop accounts key rv (fun _ p=>added_record records ad p) (with_builder_region segments ad stop) Mc Hc
(account_publish_alignment start caller stop M Base (reached_trans _ _ _ _ _ _ Enter At) Hc) (proj2 D3) Floor AdC Tc Key Wider ltac:(intros;left;reflexivity) Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell]) Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
assert(Final:builder_segments_agree caller t (with_builder_region segments ad stop)).
{ intros b len x Own Cell;change(memory(state_frame t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(initial_list_segments l1 l2 l3 d1 d2 d3);split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. intros b len a OldSeg Cell;rewrite(Final b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qz14e0.

Module Qz14e1.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14d5.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qz14b5 Qz1430.
Import Qz1431 Qz14be Qz14d4 Qz14bf Qz14e0.
Theorem allocate_catalog_account {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply catalog_frame;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(fill_catalog_account start entry fin ad tab1 accounts rv segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun _ p=>records p) Mem Dom Endian In) EntryCatalog Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & fresh & Ptr & Align & Size & Room & Next & Lists & NewRange & Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Lists|lia| |auto|].
+ intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ intros b len x S C;change(memory(state_frame t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. intros b len a OldSeg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qz14e1.

Module Qz14e2.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14be Qz14d4 Qz14bf Qz14e1.
Import Qz14d5.
Lemma catalog_same_frame {F}(s t:state 64 F)(hp:word 64)(segments:word 64->N->Prop) records zones:
state_frame t=state_frame s ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->account_list_catalog s hp segments records zones ->account_list_catalog t hp segments records zones.
Proof. intros E Bounds Old;eapply catalog_frame;[exact Old|lia|exact Bounds|auto|intros b len x S C;change(memory(state_frame t)x=memory s x);rewrite E;reflexivity]. Qed.
Theorem ensure_catalog_account {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr /\directory_growth hp segments records zones more records' zones' /\builder_segments_agree s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp accounts 20 24 segments (fun _ p=>records p) In)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
destruct(account_lookup_paths s t accounts key ptr records Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,records,zones;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 segments (fun _ p=>records p));rewrite Fr;exact In|split].
+ eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+ split;[exact Member|split;[apply directory_growth_refl|]];intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun _ p=>records p))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(allocate_catalog_account start entry fin hp accounts key (ValWord ptr) segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result & end_fields & next & fresh & Ptr & Align & Size & Room & Next & Rows & NewRange & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(added_record records hp),(added_zones zones hp fresh);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun _ p=>added_record records hp p));rewrite Exit;exact Next|split].
* eapply catalog_same_frame;[exact Exit|intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
* split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p [->|R];[right;lia|left;exact R]|apply region_transition_new_record;exact NewRange]]|]];intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qz14e2.

Module Qz14e3.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14d5.
Lemma catalog_directory_floor {F}(s:state 64 F)hp tab segments records zones:
mapped s ->catalog_directory s hp tab segments records zones ->88<=w2n hp.
Proof.
intros M(_ & _ & _ & _ & Index & _);destruct(builder_index_values s hp tab 20 24 segments (fun _ p=>records p) Index)as(Layout & _).
pose proof(builder_root_floor s tab hp M Layout)as Low;unfold sourceBase in Low;lia.
Qed.
Theorem catalog_directory_row {F}kind(s t:state 64 F)hp tab segments records zones ad k l idx rv:
catalog_directory s hp tab segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more records zones' /\catalog_directory t stop tab more records zones'.
Proof.
intros Dir A Slot W M Hi Arg Id V Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Cat).
destruct(directory_row_update kind s t hp segments records zones tab ad k l idx rv Index Cat (fun b len Own=>proj2(proj2(Bounds b len Own))) A Slot W M H Hi Arg Id V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Next & Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(repack_catalog_directory s t hp stop tab segments more records zones new Dir Ptr (catalog_directory_floor s hp tab segments records zones M Dir)(proj1 Grow) Shape _ Next Lists).
exact(run_keeps_key _ _ (proj1 accounts_key_preserved) (row_update kind,s) (proj1 M) ltac:(destruct kind;vm_compute;reflexivity) _ _ Run).
Qed.
Theorem catalog_directory_nonce {F}(s t:state 64 F)hp tab segments records zones ad l idx val rv:
catalog_directory s hp tab segments records zones ->records ad ->gas_cell s ad 24=Word l ->mapped s ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more records zones' /\catalog_directory t stop tab more records zones'.
Proof.
intros Dir A Slot M Hi L I V Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Cat).
destruct(directory_nonce_update s t hp segments records zones tab ad l idx val rv Index Cat (fun b len Own=>proj2(proj2(Bounds b len Own))) A Slot M H Hi L I V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Next & Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(repack_catalog_directory s t hp stop tab segments more records zones new Dir Ptr (catalog_directory_floor s hp tab segments records zones M Dir)(proj1 Grow) Shape _ Next Lists).
exact(run_keeps_key _ _ (proj1 accounts_key_preserved) (nonce_count_entry,s) (proj1 M) eq_refl _ _ Run).
Qed.
Import Qz14e2 Qz14c6.
Lemma catalog_directory_same_frame {F}(s t:state 64 F)hp tab segments records zones:
state_frame t=state_frame s ->catalog_directory s hp tab segments records zones ->catalog_directory t hp tab segments records zones.
Proof.
intros E (H & Name & Floor & B & Index & Lists);split;[change(heap_ptr_at(state_frame t)hp);rewrite E;exact H|split].
- change(FLOOKUP(globals(state_frame t))(strlit "bal_accounts")=Some(ValWord tab));rewrite E;exact Name.
- split;[exact Floor|split;[exact B|split]].
+ change(builder_index(state_frame t)hp tab 20 24 segments(fun _ p=>records p));rewrite E;exact Index.
+ exact(catalog_same_frame s t hp segments records zones E (fun b len Own=>proj2(proj2(B b len Own))) Lists).
Qed.
Theorem catalog_directory_remove {F}(s t:state 64 F)hp tab segments records zones ad k l rv:
catalog_directory s hp tab segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
mapped s ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
catalog_directory t hp tab segments records zones.
Proof.
intros Dir A Slot M L W Run;pose proof Dir as(H & Name & Floor & B & Index & Cat).
destruct(directory_remove_update s t hp segments records zones tab ad k l rv Index Cat (fun b len Own=>proj2(proj2(B b len Own))) A Slot M L W Run)as(Next & Lists).
split;[|split;[|exact(conj Floor(conj B(conj Next Lists)))]].
- unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (function_body guestFn_bal_list_remove_idx,s)(proj1 M) eq_refl _ _ Run);exact H.
- rewrite(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_bal_list_remove_idx,s)(proj1 M) eq_refl _ _ Run);exact Name.
Qed.
End Qz14e3.

Module Qz14e4.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.

Import Qz14e3 Qz14d5 Qz14d1.
Theorem catalog_external_write {F}(s t:state 64 F)hp stop tab segments more records zones (writes:word 64->N->Prop):
catalog_directory s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
heap_ptr_at t stop ->w2n hp<=w2n stop ->(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall x,w2n x+8<=w2n hp ->(forall b n,writes b n ->Qz13de.outside_bytes x b n) ->memory t x=memory s x) ->
(forall b n,writes b n ->covers_list_region segments b n) ->
(forall ad b n,records ad ->writes b n ->segment_apart ad 40 b n) ->
(forall ad k p len b n,records ad ->zones ad k p len ->writes b n ->segment_apart p len b n) ->
catalog_directory t stop tab more records zones /\directory_growth hp segments records zones more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same Covered RecordsAway ListsAway.
pose proof Dir as(OldH & Name & Floor & Bounds & I & Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Ext:forall b n,segments b n ->more b n)by(intros b n S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]).
split;[|split;[exact Ext|split;[auto|intros b n R;left;exact R]]].
refine(repack_catalog_directory s t hp stop tab segments more records zones zones Dir H (catalog_directory_floor s hp tab segments records zones M Dir) G Shape Tab _ _).
- refine(constant_directory_frame s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl (or_introl(or_introl eq_refl)) _ _).
+ destruct Shape as[S|(S & _)];auto.
+ intros x [Bound Out];apply Same;[exact Bound|].
intros b n W;destruct(Covered b n W)as(p & len & R & L & U);destruct(Out p len R);unfold Qz13de.outside_bytes;[left|right];lia.
- assert(Inc:forall p n,covers_list_region segments p n ->covers_list_region more p n)by(intros p n(q & len & Q & L & U);exists q,len;auto).
constructor;try assumption.
+ intros ad A k;refine(resident_list_reads_frame s t _ ad k (Lists ad A k) _).
intros x X;apply Same.
* destruct(catalog_read_segment s hp segments records zones ad k x Cat (fun b len Own=>proj2(proj2(Bounds b len Own))) A X)as(b & n & W & C);specialize(Bounds b n W);unfold contained_word in C;lia.
* intros b n W;destruct X as[->|(p & len & R & C)].
-- destruct(Rows ad A)as(q & cap & Q & L & U);specialize(Bounds q cap Q);destruct(RecordsAway ad b n A W);unfold Qz13de.outside_bytes;assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[left|right];lia.
-- destruct(ListsAway ad k p len b n A R W);unfold contained_word in C;unfold Qz13de.outside_bytes;[left|right];lia.
+ intros;apply Inc,Rows;assumption.
+ intros;apply Inc;eapply Cover;eassumption.
+ intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End Qz14e4.

Module Qz14e5.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz942 Qz1443 Qz1444 Qz14a4 Qz1441 Qz1433 Qzdf8 Qz13e7.
Import Qz14a5 Qz14aa Qz1429 Qz1430 Qz1428 Qz14bc Qz67b.
Import Qz14bd Qz14bf Qz14be.
Theorem fresh_catalog_directory {F}(start s t:state 64 F)lower tx tab segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->catalog_directory s tx tab segments records zones ->
exists stop,aligned 3 stop /\w2n tx+72<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\
catalog_directory t stop tab(with_builder_region segments tx stop)records zones.
Proof.
intros M B Enter Prior Saved Cut Run (H & Name & Base & Bounds & I & Resident).
destruct(fresh_call_block_frame start s t lower M B Enter Prior Saved Cut Run)as(old & Ptr & T & Bg & Dom & Byte & Cells).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B Enter Run)as(base & stop & Low & Next & T' & Q & A & Size & Layout).
rewrite T in T';injection T' as <-.
exists stop;split;[exact A|split;[exact Size|split;[exact T|split;[exact Q|split]]]].
- rewrite(run_keeps_key _ _ (proj1 fresh_keeps_directory) (_,s)(path_code _ _ (proj1 M) _ _ Enter)(proj2 fresh_keeps_directory) _ _ Run);exact Name.
- split;[exact Base|split].
+ intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ split.
* apply(extend_builder_index_above s t tx stop tab 20 24 3 segments (fun _ p=>records p) 88 I ltac:(lia) Dom Byte eq_refl (or_introl(or_introl eq_refl)) Base);[intros b len S;specialize(Bounds b len S);lia|exact Cells].
* eapply catalog_frame;[exact Resident|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|intros;left;assumption|].
intros b len a S Cell;apply Cells;specialize(Bounds b len S);unfold contained_word in Cell;lia.
Qed.
End Qz14e5.

Module Qz14e6.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz1429 Qz69e Qz1428 Qz6b0 Qz13de.
Definition directory_table_piece {F}(s:state 64 F)(heap tab:word 64) size stride segments b len:=
exists ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap /\w2n ord+(cap+1)*8<=w2n heap /\2<=cap /\
gas_cell s tab 80=Word(n2w cap) /\
separated_segments segments tab stride ks ns ord cap /\table_segment tab ks ns ord cap stride b len.
Theorem directory_table_piece_frame {F}(s t:state 64 F) heap stop tab size stride lanes segments more (records:word 64->Prop):
builder_index s heap tab size stride segments (fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(more=segments \/more=with_builder_region segments heap stop) ->
(forall b len,directory_table_piece s heap tab size stride segments b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
builder_index t stop tab size stride more (fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->2<=cap ->
gas_cell s tab 80=Word(n2w cap) ->separated_segments segments tab stride ks ns ord cap ->forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Min Cap Sep b len a Seg C;apply(Same b len);[exists ks,ns,ord,pos,cap;auto 8|exact C]. }
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments (fun _ p=>records p) v ->framed_builder_value t more (fun _ p=>records p) v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
pose proof(proj2(Head 80 (n2w(2*half)) ltac:(auto)))as Cap.
unfold gas_cell;apply(Cell ks ns ord _ _ Layout End ltac:(lia) Cap Sep tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;destruct Layout as((Nf & Nr & _) & Kf & Kr & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof(proj2(H 80(n2w(2*half))ltac:(auto)))as Cap.
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
exact(Cell ks ns ord pos (2*half) Layout End ltac:(lia) Cap Sep). }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos (2*half) Layout End ltac:(lia) Cap Sep ns ((2*half+1)*32) _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.
End Qz14e6.

Module Qz14e7.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.

Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Definition directory_read_piece {F}(s:state 64 F)hp tab segments records (zones:list_zones) (b:word 64) len:=
directory_table_piece s hp tab 20 24 segments b len \/(records b /\len=40) \/
exists ad k,records ad /\gas_cell s ad(account_list_offset k)=Word b /\len=24.
Lemma catalog_header_cover {F}(s:state 64 F)hp segments records zones ad k l:
account_list_catalog s hp segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
covers_list_region(zones ad k)l 24.
Proof.
intros [Lists Rows Cov Apart Pairs Limit] A Read;destruct(Lists ad A k)as(l' & d & n & cap & Slot & W & Used & Cap & Width & Order & Before & Span & Head & Buf).
rewrite Slot in Read;injection Read as <-;exact Head.
Qed.
Lemma directory_piece_bounds {F}(s:state 64 F)hp tab segments records zones:
catalog_directory s hp tab segments records zones ->forall b len,directory_read_piece s hp tab segments records zones b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros(H & Name & Floor & Bounds & I & Cat)b len [Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
pose proof(Qz1429.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End b len Piece)as Fit.
destruct Layout as((Tn & No & _) & Tk & Kn & _);destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Cat as[_ Rows _ _ _ _];destruct(Rows b R)as(q & n & Q & L & U);specialize(Bounds q n Q);lia.
- destruct(catalog_header_cover s hp segments records zones ad k b Cat A Slot)as(p & n & Z & L & U).
destruct Cat as[_ _ Cov _ _ _];destruct(Cov ad k p n A Z)as(q & m & Q & L' & U');specialize(Bounds q m Q);lia.
Qed.
Lemma catalog_pieces_apart {F}(s:state 64 F)hp tab segments records zones b len:
account_list_catalog s hp segments records zones ->covers_list_region segments b len ->
(forall ad,records ad ->segment_apart ad 40 b len) ->
(forall ad k p n,records ad ->zones ad k p n ->segment_apart p n b len) ->
forall p n,directory_read_piece s hp tab segments records zones p n ->segment_apart p n b len.
Proof.
intros Cat(q & size & Q & L & U) Rows Zones p n [Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece);destruct(Sep q size Q)as(T & K & Nn & O).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[destruct T|destruct K|destruct Nn|destruct O];unfold segment_apart;first[right;lia|left;lia].
- exact(Rows p R).
- destruct(catalog_header_cover s hp segments records zones ad k p Cat A Slot)as(d & size' & Z & L' & U');destruct(Zones ad k d size' A Z);[left|right];lia.
Qed.
End Qz14e7.

Module Qz14e8.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.

Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz14e7.
Theorem catalog_directory_piece_frame {F}(s t:state 64 F)hp (stop:word 64)tab segments more records zones:
catalog_directory s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
heap_ptr_at t stop ->w2n hp<=w2n stop ->(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,directory_read_piece s hp tab segments records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
catalog_directory t stop tab more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same;pose proof Dir as(OldH & Name & Floor & Bounds & I & Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Inc:forall p n,covers_list_region segments p n ->covers_list_region more p n).
{ intros p n(q & len & Q & L & U);exists q,len;destruct Shape as[->|(-> & _)];[auto|split;[left;exact Q|auto]]. }
refine(repack_catalog_directory s t hp stop tab segments more records zones zones Dir H (catalog_directory_floor s hp tab segments records zones M Dir) G Shape Tab _ _).
- refine(directory_table_piece_frame s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl (or_introl(or_introl eq_refl)) _ _).
+ destruct Shape as[S|(S & _)];auto.
+ intros b len Seg a C;exact(Same b len (or_introl Seg)a C).
- constructor;try assumption.
+ intros ad A k;destruct(Lists ad A k)as(l & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf).
assert(Field:gas_cell t ad(account_list_offset k)=Word l).
{ unfold gas_cell;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold contained_word].
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->gas_cell t l off=gas_cell s l off).
{ intros off O;unfold gas_cell;apply(Same l 24);[right;right;exists ad,k;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold vector_words;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
+ intros;apply Inc,Rows;assumption.
+ intros;apply Inc;eapply Cover;eassumption.
+ intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End Qz14e8.

Module Qz14e9.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.

Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz14e7.
Definition catalog_address_floor(directory:word 64)(records:word 64->Prop)(zones:list_zones)(lo:N):=
lo<=w2n directory /\(forall ad,records ad ->lo<=w2n ad) /\
forall ad k b len,records ad ->zones ad k b len ->lo<=w2n b.
Lemma catalog_read_piece_floor {F}(s:state 64 F)hp directory segments records zones lo:
account_list_catalog s hp segments records zones ->
catalog_address_floor directory records zones lo ->
forall b len,directory_read_piece s hp directory segments records zones b len ->lo<=w2n b.
Proof.
intros Cat (Tab & Records & Lists) b len [Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
destruct Layout as((Tn & No & _) & Tk & Kn & _).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exact(Records b R).
- destruct(catalog_header_cover s hp segments records zones ad k b Cat A Slot)as(p & n & Z & Low & High).
pose proof(Lists ad k p n A Z);lia.
Qed.
Lemma catalog_address_floor_after_growth hp directory segments records zones more rs zs lo:
catalog_address_floor directory records zones lo ->lo<=w2n hp ->
directory_growth hp segments records zones more rs zs ->
catalog_address_floor directory rs zs lo.
Proof.
intros(T & Records & Lists) Bound (_ & R & Z);split;[exact T|split].
- intros ad A;destruct(R ad A)as[Old|New];[exact(Records ad Old)|lia].
- intros ad k b n A B;destruct(Z b n ltac:(exists ad,k;auto))as[(peer & j & Old & Own)|New];[exact(Lists peer j b n Old Own)|lia].
Qed.

Import Qz14aa.
End Qz14e9.

Module Qz14ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz149f.
Definition scoped_transaction_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
let owns:=plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx in
exists hp old fresh,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\w2n bs+80<=w2n tx /\w2n tx+72<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group s hp owns(old++fresh) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
End Qz14ea.

Module Qz14eb.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14ea Qz149f.
Definition scoped_transaction_key_words {F}(s:state 64 F)bs pl rows n bo arr tx log builder key width:=
forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,query_words key width x ->exists r b len,List.In r fresh /\instance_segments r b len /\contained_word b len x.
Theorem scoped_block_peer_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder br dst key value ret:
let owns:=plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx in
mapped s ->scoped_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size br<=dimword 64 ->scoped_transaction_key_words s bs pl rows n bo arr tx log builder key(record_key_size br) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
scoped_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros owns M (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin D Dest K V Fit Query Run.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
rewrite D in Dptr;injection Dptr as Di.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
specialize(Query hp old fresh Block Tx Group).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(set_group_member s t hp owns pre item (post++fresh) key value ret Group Unique Bounds
ltac:(rewrite Dsize;intros x Q;destruct(Query x Q)as(r & b & len & R & Seg & Cell);exists b,len;split;[right;exists r;split;[apply in_or_app;right;apply in_or_app;right;exact R|exact Seg]|exact Cell])
ltac:(now rewrite Dsize) H Al Limit M ltac:(congruence) K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec & <- & Member).
destruct(row_binding_member s tx _ _ spec Tx Member)as(xs & peer & ys & Seq & ((_ & Slot) & _)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:instance_segments peer(table_address peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(instance_span s hp peer _ _ (proj1(proj1 Group peer Inside)) Seg))as B.
unfold gas_cell;apply(Keep (table_address peer)88);[right;exists peer;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item (post++fresh) a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Definition transaction_key_words {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
scoped_transaction_key_words s bs pl rows n bo arr tx log builder.
Theorem active_block_peer_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder br dst key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size br<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder key(record_key_size br) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24.
Proof. exact(scoped_block_peer_set s t bs pl rows n bo arr tx log builder br dst key value ret). Qed.
End Qz14eb.

Module Qz14ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz681 Qz17c Qz161 Qz6b0 Qz67d Qz186 Qz183.
Import Qz9f7.
Import Qz9fc Qz9fd Qzefa Qz1444 Qz52c Qz67c.
Theorem setter_array_origin {F}(s t:state 64 F)hp top r q owns key value ret:
instance_ready s hp r ->instance_ready t top q ->table_address q=table_address r ->apart_from owns r ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall a,query_words key(table_bytes r)a ->exists b n,owns b n /\contained_word b n a) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros(Base & W & Wide & Min & Ak & An & Ao & End & Shape) Final Address Away Bounds Query Fit H Al Hi M T K V Run.
set(tab:=table_address r)in *;set(a:=table_arrays_at r)in *;set(size:=table_bytes r)in *;set(stride:=table_stride r)in *.
pose proof(proj1(apart_as_segments _ _)Away)as Sep.
destruct Shape as[(Lay & Head & Empty)|(pos & next & Ready & Range & Twice)].
- destruct(empty_table_set_ready s t tab (n2w 1) size stride (array_keys a)(array_nodes a)(array_order a)(n2w 0)(array_capacity a)(Word value) ret M T V Empty Head ltac:(change(1<=2*array_half a);lia) ltac:(change(0<2*array_half a);lia) Lay Run)as(G & Live).
assert(R:instance_ready t hp r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply singleton_ready_routed;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a /\2=2*1);lia]. }
left;exact(reusable_address_unique t top hp q r (fresh_instance_is_reusable t top q Final)(fresh_instance_is_reusable t hp r R) Address).
- set(P:=fun ks ns ord cap=>separated_segments owns tab stride ks ns ord cap /\((ks=array_keys a /\ns=array_nodes a /\ord=array_order a /\cap=array_capacity a) \/w2n hp<=w2n ks)).
assert(Entry:owned_heap_table s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[split;[exact Sep|left;repeat split;reflexivity]|].
exact(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(insert_owned_heap_table s t tab hp key (Word value) ret size stride (table_lanes r) P Entry
ltac:(intros ks ns ord cap sn so [Old Origin] N O;split;[intros b n B;destruct(Old b n B)as(Head & _);specialize(Bounds b n B);split;[exact Head|split;[left;lia|split;left;lia]]|right;lia]) H Al Hi Base W eq_refl
ltac:(intros ks ns ord cap p nx Rd [S Origin];pose proof Rd as(((_ & _ & _ & _ & Small & _) & _) & _);
apply resident_from_separation;[unfold table_key_width in W;lia|exact Small|exact Fit|intros x X;destruct(Query x X)as(b & n & B & L & U);specialize(Bounds b n B);lia|];
intros x X;destruct(Query x X)as(b & n & B & Cell);destruct(S b n B)as(A1 & A2 & A3 & A4);unfold table_regions;
pose proof(contained_outside _ _ _ _ _ Cell A1);pose proof(contained_outside _ _ _ _ _ Cell A2);pose proof(contained_outside _ _ _ _ _ Cell A3);pose proof(contained_outside _ _ _ _ _ Cell A4);tauto)
M T K V Run)as(stop & Ptr & Align & Room & ks & ns & ord & half & p & nx & (S & Origin) & Rd & Count & Twice' & Min' & Ak' & An' & Ao' & End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:instance_ready t stop(replace_arrays r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
pose proof(reusable_address_unique t top stop q (replace_arrays r new)(fresh_instance_is_reusable t top q Final)(fresh_instance_is_reusable t stop _ R) Address)as ->.
destruct Origin as[(-> & -> & -> & Cap)|Fresh];[left|right;exact Fresh].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity.
Qed.
End Qz14ec.

Module Qz14ed.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Import Qz14ec.
Theorem group_member_array_origin {F}(s t:state 64 F)hp stop owns pre r post a key value ret:
instance_group s hp owns(pre++r::post) ->List.NoDup(map table_address(pre++r::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns(pre++post)b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
instance_group t stop owns(pre++replace_arrays r a::post) ->
replace_arrays r a=r \/w2n hp<=w2n(array_keys a).
Proof.
intros Group Unique Bounds Query Fit H Al High M T K V Run Final.
assert(In:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
assert(After:List.In(replace_arrays r a)(pre++replace_arrays r a::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r In)as(Ready & Sep).
refine(setter_array_origin s t hp stop r (replace_arrays r a)(other_segments owns(pre++post)) key value ret Ready (proj1(proj1 Final _ After)) eq_refl _ _ Query Fit H Al High M T K V Run).
- intros b n c k [O|(q & Q & S)] C;[exact(Sep b n c k O C)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
refine(proj2 Group r q In Q' _ b n c k S C).
intro Eq;rewrite map_app in Unique;cbn [map]in Unique;pose proof(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address r) Unique)as N;apply N;rewrite <-map_app,Eq;apply in_map;exact Q.
- intros b n [O|(q & Q & S)];[exact(Bounds b n O)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
destruct(proj1(proj1 Group q Q'))as(Base & Width & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live Base Wide b n S).
Qed.
End Qz14ed.

Module Qz14ee.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14ed Qz1444.
Theorem framed_owned_record_set_origin {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret extra:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from extra item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\
instance_group t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n top) /\
(forall b len x,owns b len \/extra b len ->contained_word b len x ->memory t x=memory s x) /\
forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
(forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\table_address q=table_address r /\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->table_address r<>tab ->List.In r(old++fresh)).
Proof.
intros owns (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Extra Sep Run.
set(regions:=fun b len=>owns b len \/extra b len).
assert(Full:instance_group s hp regions(old++fresh)).
{ split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy & Away);split;[exact Rdy|].
intros base len c k [O|E] Seg;[exact(Away base len c k O Seg)|exact(Sep hp old fresh H Block Tx Group item In base len c k E Seg)]. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|E];[exact(Bounds b len O)|exact(Extra hp H b len E)]. }
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. specialize(Query hp old fresh Block Tx Group);rewrite ListEq in Unique,Full,Query.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp regions pre item post key value ret Full Unique RegionBounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & [O|[E|(q & InQ & Diff & Seg)]] & C);exists b,len;split;try exact C;
[left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
pose proof(group_member_array_origin s t hp stop regions pre item post a key value ret Full Unique RegionBounds
ltac:(rewrite Size;intros cell Q;destruct(Query cell Q)as(b & len & [O|[E|(q & InQ & Diff & Seg)]] & C);exists b,len;split;try exact C;
[left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run Kept)as Origin.
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;left;assumption|assumption]).

pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[lia|split]]].
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[rewrite <-NewList;exact Kept|split].
* intros h Y;unfold heap_ptr_at in Y;rewrite H in Y;injection Y as <-;lia.
* split;[intros b len x In Cell;exact(Keep b len x (or_introl In) Cell)|].
intros h xs ys Hp B Y Gr;unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Group B Y Gr)as(<- & <-).
split.
-- intros q Q;rewrite <-NewList in Q;rewrite ListEq;apply in_app_or in Q as[L|[<-|R]].
++ exists q;split;[apply in_or_app;left;exact L|auto].
++ exists item;split;[apply in_or_app;right;left;reflexivity|split;[reflexivity|exact Origin]].
++ exists q;split;[apply in_or_app;right;right;exact R|auto].
-- intros r In NotDestination;rewrite <-NewList;rewrite ListEq in In;apply in_app_or in In as[L|[<-|R]].
++ apply in_or_app;left;exact L.
++ congruence.
++ apply in_or_app;right;right;exact R.
Qed.

Theorem framed_peer_record_set_origin {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret extra:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from extra item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\
instance_group t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n top) /\
(forall b len x,owns b len \/extra b len ->contained_word b len x ->memory t x=memory s x) /\
forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
(forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\table_address q=table_address r /\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->table_address r<>tab ->List.In r(old++fresh)).
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
eapply(framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
G Member Slot M T K V Fit);[|exact Extra|exact Sep|exact Run].
intros hp old fresh Bl Tx Gr a Q;destruct(Query hp old fresh Bl Tx Gr a Q)as(b & len & [O|Peer] & W).
- exists b,len;exact(conj(or_introl O)W).
- exists b,len;exact(conj(or_intror(or_intror Peer))W).
Qed.

Theorem framed_peer_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret extra:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from extra item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\
instance_group t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n top) /\
forall b len x,owns b len \/extra b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
destruct(framed_peer_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit Query Extra Sep Run)
as(stop & os & fs & P & Al & Hi & Bl & Tx & Group & Grow & Keep & Origin).
exists stop,os,fs;exact(conj P(conj Al(conj Hi(conj Bl(conj Tx(conj Group(conj Grow Keep))))))).
Qed.
End Qz14ee.

Module Qz14ef.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.

Import Qz14e3 Qz14d5 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51 Qz14e1.
Lemma catalog_directory_same_data {F}(s t:state 64 F)hp tab segments records zones:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_directory s hp tab segments records zones ->
catalog_directory t hp tab segments records zones.
Proof.
intros D Dom Byte (H & Name & Floor & Bounds & I & Cat).
pose proof(f_equal fst D:memory t=memory s)as Mem;pose proof(f_equal snd D:globals t=globals s)as Gl.
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[rewrite Gl;exact Name|split;[exact Floor|split;[exact Bounds|split]]]].
- exact(builder_index_transport s t hp tab 20 24 segments(fun _ p=>records p) Mem Dom Byte I).
- eapply catalog_frame;[exact Cat|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|auto|intros b len a S C;rewrite Mem;reflexivity].
Qed.
Definition outside_catalog (records:word 64->Prop)(zones:list_zones) (buf:word 64) n:=
(forall ad,records ad ->segment_apart ad 40 buf n) /\forall ad k p len,records ad ->zones ad k p len ->segment_apart p len buf n.
Lemma catalog_directory_storage_key_frame {F}(s t:state 64 F)hp tab segments records zones buf:
mapped s ->catalog_directory s hp tab segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
catalog_directory t hp tab segments records zones.
Proof.
intros M Dir Gl Dom Byte Keep Cover (Rows & Away).
refine(proj1(catalog_external_write s t hp hp tab segments segments records zones (fun b len=>b=buf /\len=52) Dir M Dom Byte
ltac:(unfold heap_ptr_at;rewrite Gl;exact(proj1 Dir)) (N.le_refl _) (or_introl eq_refl) ltac:(rewrite Gl;reflexivity) _ _ _ _)).
- intros x B Out;apply Keep;exact(Out buf 52(conj eq_refl eq_refl)).
- intros b len(-> & ->);exact Cover.
- intros ad b len R (-> & ->);exact(Rows ad R).
- intros ad k p len b n A Z(-> & ->);exact(Away ad k p len A Z).
Qed.
End Qz14ef.

Module Qz14f0.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Import Qz50 Qz1444.
Import Qzefa Qzd60.
Definition account_write_member {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:=
gas_cell s tx 16=Word(table_address r) /\
exists hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) /\
List.In r fresh.

Definition retains_account_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:=
forall r,account_write_member s bs pl rows n bo arr tx log builder r ->
account_write_member t bs pl rows n bo arr tx log builder r.

Lemma account_write_member_in_group {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:
account_write_member s bs pl rows n bo arr tx log builder r ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r fresh.
Proof.
intros(_ & h & os & fs & B & Y & Group & In) Bl Tx Gr.
destruct(record_groups_agree s h hp bs tx _ _ os fs old fresh _ _ B Y Group Bl Tx Gr)as(<- & <-).
exact In.
Qed.

Lemma account_write_member_at_slot {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r(old++fresh) ->gas_cell s tx 16=Word(table_address r) ->
account_write_member s bs pl rows n bo arr tx log builder r.
Proof.
intros B T G InR Slot.
assert(Row:List.In (Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh _ T Row)as(pre & q & post & Cut & ((_ & SlotQ) & _)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:table_address r=table_address q).
{ change(gas_cell s tx 16=Word(table_address q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj1(proj1 G q (in_or_app _ _ _ (or_intror InQ))))as Q.
pose proof(reusable_address_unique s hp hp r q (fresh_instance_is_reusable s hp r R)
(fresh_instance_is_reusable s hp q Q) E)as ->.
split;[exact Slot|exists hp,old,fresh;exact(conj B(conj T(conj G InQ)))].
Qed.

Lemma account_write_header_frame {F}(s t:state 64 F)tx:
w2n tx+72<=dimword 64 ->table_bindings_frame s t tx 72 ->
gas_cell t tx 16=gas_cell s tx 16.
Proof.
intros Fit (_ & Keep);unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma account_write_frame_lists {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t tx)tx_rows fresh ->
instance_group t top(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
gas_cell t tx 16=gas_cell s tx 16 ->
retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros B T G B' T' G' Word r Member.
pose proof(account_write_member_in_group s hp bs pl rows n bo arr tx log builder old fresh r Member B T G)as InR.
split;[rewrite Word;exact(proj1 Member)|exists top,old,fresh;exact(conj B'(conj T'(conj G' InR)))].
Qed.

Lemma table_groups_data_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
w2n hp<=w2n top ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->table_bindings_frame s t bs 80 ->table_bindings_frame s t tx 72 ->
(forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\instance_group t top owns(old++fresh).
Proof.
intros owns Block Tx Group Larger BF TF Dom Byte Bs TxF Keep;split.
- apply(transfer_table_bindings s t bs _ _ 80 BF);[|exact Bs|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 TF);[|exact TxF|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ exact(group_data_frame s t hp top owns _ Group Larger Dom Byte Keep).
Qed.

Lemma account_write_member_width {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:
account_write_member s bs pl rows n bo arr tx log builder r ->table_bytes r=20.
Proof.
intros(Slot & hp & old & fresh & B & T & G & InR).
assert(Row:List.In (Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh _ T Row)as(pre & q & post & Cut & ((_ & SlotQ) & Width & _)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:table_address r=table_address q).
{ change(gas_cell s tx 16=Word(table_address q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r (in_or_app _ _ _ (or_intror InR))))as R.
pose proof(proj1(proj1 G q (in_or_app _ _ _ (or_intror InQ))))as Q.
now rewrite(reusable_address_unique s hp hp r q (fresh_instance_is_reusable s hp r R)
(fresh_instance_is_reusable s hp q Q) E).
Qed.

Lemma account_write_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
state_frame t=state_frame s ->retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros Frame r R;change(account_write_member(state_frame t)bs pl rows n bo arr tx log builder r).
now rewrite Frame.
Qed.
End Qz14f0.

Module Qz14f1.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14ee Qz14e8 Qz14e7 Qz14e3 Qz14be Qz14d5 Qz14ef Qz1431 Qz1427 Qz13e5 Qz2f5 Qz1429 Qz1430.
Import Qz14f0.
Definition catalog_separates_table segments records zones r:=
forall b len,instance_segments r b len ->covers_list_region segments b len /\outside_catalog records zones b len.
Definition external_regions (segments:word 64->N->Prop)(hp stop:word 64):=
if decide(w2n hp+24<=w2n stop) then with_builder_region segments hp stop else segments.
Theorem catalog_owned_record_set_provenance {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_directory s hp directory segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top,let more:=external_regions segments hp top in w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top directory more records zones /\
exists os fs,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os /\List.Forall2(represents_block_row t tx)tx_rows fs /\instance_group t top owns(os++fs) /\
(forall xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s hp owns(xs++ys) ->
(forall q,List.In q(os++fs) ->exists r,List.In r(xs++ys) /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->table_address r<>tab ->List.In r(os++fs))) /\
gas_cell t tx 16=gas_cell s tx 16 /\
(forall r,List.In r(os++fs) ->apart_from external r) /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->
contained_word b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(H & Name & Floor & Bounds & I & Cat).
set(extra:=fun b len=>directory_read_piece s hp directory segments records zones b len \/external b len).
assert(Size:forall h,heap_ptr_at s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len [Piece|Ext];unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
- exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece).
- exact(BoundsExternal b len Ext). }
assert(Apart:forall h old fresh,heap_ptr_at s h -> List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->apart_from extra item).
{ intros h old fresh P B Y Group item In b len c k [Piece|Ext] Seg.
2:{ exact(ApartExternal h old fresh P B Y Group item In b len c k Ext Seg). }
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(Sep old fresh B Y Group item In c k Seg)as(Cov & Ra & Za).
exact(catalog_pieces_apart s hp directory segments records zones c k Cat Cov Ra Za b len Piece). }
assert(ExtendedQuery:forall h xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(Qz14ee.framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit ExtendedQuery Size Apart Run)
as(top & os & fs & P & Align & Hi & Bl & Tx & Group & Grow & Keep & Origin).
pose proof(Grow hp H)as Grows.
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top))by(unfold more,external_regions;destruct(decide _);auto).
exists top;fold more;split;[exact Grows|split].
- split;[intros b len S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]|split;[auto|intros b len R;left;exact R]].
- split.
2:{ exists os,fs;split;[exact Bl|split;[exact Tx|split]].
- split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy & Away);split;[exact Rdy|intros b len c k O Seg;exact(Away b len c k(or_introl O)Seg)].
- split;[intros xs ys B Y Gr;exact(Origin hp xs ys H B Y Gr)|].
pose proof G as(h & _ & _ & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
+ apply(account_write_header_frame s t tx ltac:(pose proof(w2n_lt hp);lia)).
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a Cell;apply(Keep tx 72 a);[left;right;auto|exact Cell].
+ split.
* intros q In b len c k Ext Seg;exact(proj2(proj1 Group q In)b len c k(or_intror(or_intror Ext))Seg).
* split.
-- intros b len a Ext W;exact(Keep b len a (or_intror(or_intror Ext)) W).
-- intros b len a D W;exact(Keep b len a (or_intror(or_introl D)) W). }
refine(catalog_directory_piece_frame s t hp top directory segments more records zones Dir M (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) P Grows Shape _ _).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run).
+ intros b len Seg a C;exact(Keep b len a (or_intror(or_introl Seg)) C).
Qed.
End Qz14f1.

Module Qz14f2.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz9f2 Qza4.
Import Qzdf9 Qz14f1 Qz1444.
Import Qz14f0.
Definition catalog_table_snapshot {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:=
exists old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) /\
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item.
Theorem catalog_snapshot_frame_with_write {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:
let buf:=block_key_address bs in
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
catalog_table_snapshot t hp bs pl rows n bo arr tx log builder segments records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros buf (old & fresh & Block & Tx & Gr & Sep) Lo End High Dom Byte W.
assert(Bs:table_bindings_frame s t bs 80)by(split;[exact Dom|intros a [L E];apply W;left;lia]).
assert(TxFrame:table_bindings_frame s t tx 72)by(split;[exact Dom|intros a [L E];apply W;right;lia]).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Keep:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len (active_key_region bs pl rows n bo arr tx log builder) Sg).
unfold segment_apart in Away;apply W;lia. }
destruct(table_groups_data_frame s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr (N.le_refl _) ltac:(lia) Fit Dom Byte Bs TxFrame Keep)
as(B & T & Group).
split;[exists old,fresh;exact(conj B(conj T(conj Group Sep)))|].
exact(account_write_frame_lists s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr B T Group (account_write_header_frame s t tx Fit TxFrame)).
Qed.

Theorem catalog_snapshot_frame {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:
let buf:=block_key_address bs in
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
catalog_table_snapshot t hp bs pl rows n bo arr tx log builder segments records zones.
Proof.
intros buf Snap Lo End Fit Dom Byte W.
exact(proj1(catalog_snapshot_frame_with_write s t hp bs pl rows n bo arr tx log builder segments records zones Snap Lo End Fit Dom Byte W)).
Qed.
End Qz14f2.

Module Qz14f3.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz9f2 Qza4.
Import Qzdf9 Qz14f1 Qz1444.
Import Qz14f2 Qz14d5 Qz1430.
Import Qz14ef Qz66d Qz14eb Qz14be Qz39b Qz5c4.
Definition catalog_protected_region segments records zones b len:=
covers_list_region segments b len /\outside_catalog records zones b len.

Lemma catalog_protected_region_after_growth hp segments records zones more rs zs b len:
catalog_protected_region segments records zones b len ->
w2n b+len<=w2n hp ->directory_growth hp segments records zones more rs zs ->
catalog_protected_region more rs zs b len.
Proof.
intros ((p & n & P & L & U) & RecordApart & ListApart) End (Ext & Records & Regions);split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply RecordApart;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer & j & Old & S)|Low];[exact(ListApart peer j q cap Old S)|right;lia].
Qed.
Lemma catalog_transaction_key_segments {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones key width:
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
transaction_key_words s bs pl rows n bo arr tx log builder key width ->
forall a,query_words key width a ->exists b len,segments b len /\contained_word b len a.
Proof.
intros (old & fresh & B & Y & Group & Sep) Words a Query.
destruct(Words hp old fresh B Y Group a Query)as(r & b & len & R & Seg & Cell).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact R).
destruct(Sep r In b len Seg)as((p & cap & P & L & U) & _).
exists p,cap;split;[exact P|unfold contained_word in *;lia].
Qed.
Lemma catalog_protected_word segments records zones b len a:
catalog_protected_region segments records zones b len ->contained_word b len a ->
(exists p n,segments p n /\contained_word p n a) /\
(forall p n,catalog_regions records zones p n ->Qz13de.outside_bytes a p n).
Proof.
intros ((p & n & P & L & U) & _ & Z) Cell;split.
- exists p,n;split;[exact P|unfold contained_word in *;lia].
- intros q cap (ad & k & A & Own);destruct(Z ad k q cap A Own);
unfold contained_word in Cell;unfold Qz13de.outside_bytes;[right|left];lia.
Qed.
End Qz14f3.

Module Qz14f4.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Import Qz50 Qz1444.
Import Qz1443 Qz14aa Qz14be Qz14e9 Qz14f1 Qz14f3 Qz1430 Qz186 Qz13e7 Qz9ec Qz436.
Import Parameters.
Definition block_catalog_views {F}(s:state 64 F)hp bs segments records zones:=
(forall items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->
forall r,List.In r items ->catalog_separates_table segments records zones r) /\
(forall r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
instance_ready s hp r ->catalog_separates_table segments records zones r).

Lemma instance_segment_after_header {F}(s:state 64 F)hp r:
instance_ready s hp r ->forall b len,instance_segments r b len ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape)b len Segment.
assert(L:exists pos,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem prepared_block_catalog {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=directory_segments directory last hp in
catalog_directory s hp directory parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_address_floor directory (fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
block_catalog_views s hp bs parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)bs 80 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)buf 64 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)(block_key_address bs)52 /\
forall cell,w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd (hp & log & directory & buf & items & H & Journal & Buf & Built & Place & Fit & Rows & Group & Unique & Bounds).
destruct(initialized_empty_account_directory s directory buf hp Built ltac:(lia))as(last & Name & Index & Gap & After & Empty).
set(parts:=directory_segments directory last hp).
assert(Located:88<=w2n directory /\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->catalog_protected_region parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+ intros b len (L & S & E & _);auto.
+ split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+ split.
* intros old B R;destruct(bound_instance_list_unique s hp hp bs _ items old Rows B
(fun r In=>proj1(proj1 Group r In)) R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
assert(S:withdrawal_block_regions bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,directory_segments,segment_apart in *;destruct A;repeat split;try lia.
* intros r Global Ready b len Segment;apply Protected.
assert(Addr:table_address r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(table_address r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(instance_segment_after_header s hp r Ready b len Segment)as Earlier.
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+ split.
* apply Protected;unfold parts,directory_segments,sourceBase in *;repeat split;lia.
* split.
-- apply Protected;unfold parts,directory_segments;repeat split;lia.
-- split.
++ apply Protected;unfold parts,directory_segments;unfold sourceBase in Low;repeat split;lia.
++ intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n sponge_frontier)with 2701132496 in Floor.
unfold parts,directory_segments,sourceBase in *;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.
End Qz14f4.

Module Qz14f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1443 Qz14f4 Qz1433 Qzd63 Qz14be Qzc30 Qz1444 Qzefa Qz13e7 Qzd69 Qz46 Qz9fd Qzc2d Qzd60 Qz1441 Qz9f7 Qz39b Qzd6a Qz50 Qz9c4 Qz162 Qz6b5 Qz6b0 Qz6af Qz67b Qz183 Qzdb.
Open Scope N_scope.

Definition block_words_frame {F}(s t:state 64 F)(hp bs:word64):=
forall a,88<=w2n a ->w2n a+8<=w2n hp ->
w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->memory t a=memory s a.

Local Lemma keep_index_instance {F}(s t:state 64 F)hp top bs r:
instance_ready s hp r ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
block_words_frame s t hp bs ->apart_from(fun b len=>b=bs /\len=80)r ->instance_ready t top r.
Proof.
intros R Grow Dom Byte Keep Apart.
pose proof R as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content Grow Width eq_refl Dom Byte _).
intros b n a S (Lo & Hi).
pose proof(instance_span s hp r b n R S)as(Lower & End).
pose proof(Apart bs 80 b n (conj eq_refl eq_refl) S)as Away.
unfold segment_apart in Away;unfold sourceBase in Base;apply Keep;lia.
Qed.

Section BlockTables.
Context {F:Type}.
Variables (s t:state 64 F)(hp top bs:word64).
Hypothesis Grow:w2n hp<=w2n top.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byte:be t=be s.
Hypothesis Keep:block_words_frame s t hp bs.
Hypothesis Header:88<=w2n bs /\w2n bs+80<=w2n hp.
Hypothesis BuilderIndex:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false).

Local Lemma keep_block_slots items:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items.
Proof.
intros Rows.
set(plan:=block_rows++[account_index_table])in *.
assert(Slots:forall row,List.In row plan ->record_offset row<=48 \/record_offset row=72).
{ unfold plan;intros row H;cbn[block_rows account_index_table List.app List.In]in H.
repeat destruct H as[<-|H];try (left;reflexivity);try (left;vm_compute;discriminate);try (right;reflexivity);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs ((D & Slot) & Width & Stride) Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)].
split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Slot| | |]].
all:specialize(Slots spec(or_introl eq_refl));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros q In;apply Slots;now right.
Qed.

Local Lemma index_outside_block r items:
apart_from(builder_protected_segments bs hp items)r ->
apart_from(fun b len=>b=bs /\len=80)r.
Proof.
intros A b len c k (-> & ->) S.
pose proof(A(n2w 88)(w2n bs+80-88)c k (or_introl(conj eq_refl eq_refl)) S)as H.
unfold segment_apart in H|-*;change(w2n(n2w 88:word 64))with 88 in H.
pose proof(proj1 Header)as Low;destruct H;[left|right];lia.
Qed.
Theorem framed_indexed_block_tables pl rows n bo arr:
heap_ptr_at s hp ->heap_ptr_at t top ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
indexed_block_tables s bs pl rows n bo arr ->indexed_block_tables t bs pl rows n bo arr.
Proof.
intros H P J K (h & log & buf & items & r & Old & Journal & Buffer & Align & Arr & Fit & Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch).
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items).
{ exact(keep_block_slots items Rows). }
assert(G:instance_group t top(buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp top _ items Group Grow Dom Byte).
intros q b len a In S (Lo & Hi).
pose proof(instance_span s hp q b len (proj1(proj1 Group q In)) S)as(Lower & End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
assert(Seg:buffer_block_regions bs pl rows n log bo arr buf bs 80)by(left;auto).
pose proof(proj2(proj1 Group q In)bs 80 b len Seg S)as A.
unfold segment_apart in A;unfold sourceBase in Min;apply Keep;lia. }
exists top,log,buf,items,r;split;[exact P|split;[now rewrite J|split;[now rewrite K|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact B|split;[exact G|split;[exact ND|split]]]]]].
- intros b len Seen;specialize(Bounds b len Seen);lia.
- split;[now rewrite BuilderIndex|].
split;[exact Width|split;[exact Order|split;[exact(keep_index_instance s t hp top bs r Ready Grow Dom Byte Keep (index_outside_block r _ Apart))|split;[|exact Scratch]]]].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
+ exact(Apart b len c k (or_introl Prefix) Segment).
+ right;pose proof(instance_span s hp r c k Ready Segment)as(_ & End);lia.
+ exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
Qed.

Theorem framed_block_catalog_views pl rows n bo arr segments records zones:
heap_ptr_at s hp ->indexed_block_tables s bs pl rows n bo arr ->block_catalog_views s hp bs segments records zones ->
block_catalog_views t top bs segments records zones.
Proof.
intros H (h & log & buf & rows0 & r & Old & Journal & Buffer & Align & Arr & Fit & Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
(Peers & IndexView).
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])rows0)
by(exact(keep_block_slots rows0 Rows)).
assert(R:forall q,List.In q rows0 ->instance_ready s hp q)by(intros q In;exact(proj1(proj1 Group q In))).
assert(ReadyTop:forall q,List.In q rows0 ->instance_ready t top q).
{ intros q In;apply(keep_index_instance s t hp top bs q (R q In)Grow Dom Byte Keep).
intros b len d size (-> & ->) S;apply(proj2(proj1 Group q In)bs 80 d size);[left;auto|exact S]. }
split.
- intros other B' R' q In.
assert(Same:other=rows0).
{ exact(bound_instance_list_unique t top top bs _ other rows0 B' B R'
ReadyTop). }
subst other;exact(Peers rows0 Rows R q In).
- intros q Name Q.
assert(Same:q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r (keep_index_instance s t hp top bs r Ready Grow Dom Byte Keep (index_outside_block r _ Apart)))).
rewrite BuilderIndex,Index in Name;injection Name as Address;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End BlockTables.

Lemma older_indexed_block_tables {F}(s t:state 64 F)hp top bs:
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
88<=w2n bs /\w2n bs+80<=w2n hp ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
forall pl rows n bo arr,heap_ptr_at s hp ->heap_ptr_at t top ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
indexed_block_tables s bs pl rows n bo arr ->indexed_block_tables t bs pl rows n bo arr.
Proof.
intros Grow D B Keep;apply(framed_indexed_block_tables s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
Lemma older_block_catalog_views {F}(s t:state 64 F)hp top bs:
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
88<=w2n bs /\w2n bs+80<=w2n hp ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
forall pl rows n bo arr segments records zones,
heap_ptr_at s hp ->indexed_block_tables s bs pl rows n bo arr ->block_catalog_views s hp bs segments records zones ->
block_catalog_views t top bs segments records zones.
Proof.
intros Grow D B Keep;apply(framed_block_catalog_views s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
End Qz14f5.

Module Qz14f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1d Qz17 Qz2ff Qz1c7 Qzd21 Qz1c8 Qz3a6 Qz1b Qz50 Qz1a2 Qz684 Qz5f6 Qzcff Qz9ff Qz9b4 Qz6e2 Qz8c Qzf Qz10 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section TransactionTrace.
Context {F:Type}.
Variable invariant:state 64 F->Prop.
Hypothesis frame_closed:forall s t,state_frame t=state_frame s ->invariant s ->invariant t.
Variable start:state 64 F.
Variable lower:N.
Hypothesis decoder_returns:forall s t ret,
reached Qz1d.entry_call start tx_decoder_body s ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->invariant s ->invariant t.
Hypothesis transaction_returns:forall s t ret,
reached Qz1d.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->invariant s ->invariant t.

Lemma transaction_local_frame (s t:state 64 F) k e:
evaluate(Assign Local k e,s)=(None,t) ->state_frame t=state_frame s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate].
intros [= <-];reflexivity.
Qed.

Lemma transaction_continuation_invariant (s t:state 64 F):
mapped start ->reached Qz1d.entry_call start tx_cont s ->
evaluate(tx_cont,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Table;destruct(seq_done _ _ _ _ Run)as(u & First & Rest).
rewrite evaluate_eqn in First;injection First as <-.
destruct(seq_done _ _ _ _ Rest)as(v & Call & More).
destruct(seq_done _ _ _ _ More)as(w & Sk & Advance);rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Visit:reached Qz1d.entry_call start tx_call s)by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
assert(NZ:clock s<>0)by(exact(returned_discard_has_clock _ _ _ _ Call)).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(R:reached Qz1d.entry_call start tx_body en)by(eapply reached_child;[exact Visit|apply called_run with(rt:=rt);exists vs;auto]).
pose proof(evaluate_clock _ _ _ _ Advance)as C;change(clock t<=clock z)in C.
pose proof(transaction_returns _ _ _ R Body ltac:(lia) (frame_closed s en eq_refl Table))as Z.
apply(frame_closed _ _ (transaction_local_frame _ _ _ _ Advance)).
refine(frame_closed z _ _ Z);reflexivity.
Qed.
Lemma transaction_iteration_invariant (s t:state 64 F):
mapped start ->
reached Qz1d.entry_call start tx_iteration s ->evaluate(tx_iteration,s)=(None,t) ->
lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Tab;pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold tx_iteration in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(tx_decoder_body,en))as[[r|]z]eqn:Decode;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(tx_cont,?st)]=>set(cont:=st)in * end.
destruct(evaluate(tx_cont,cont))as[o last]eqn:Tail;injection Run as -> <-.
assert(Entry:Qz7e.entry_call s(strlit "decode_transaction")decode_args tx_decoder_body ls rt)
by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]).
assert(D:reached Qz1d.entry_call start tx_decoder_body en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Entry]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(C:reached Qz1d.entry_call start tx_cont cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
change(lower<=clock last)in Cut.
pose proof(evaluate_clock _ _ _ _ Tail)as C1;change(clock last<=clock z)in C1.
pose proof(evaluate_clock _ _ _ _ Decode)as C2.
pose proof(decoder_returns en z _ D Decode ltac:(lia) (frame_closed s en eq_refl Tab))as Tz.
pose proof(transaction_continuation_invariant cont last M C Tail Cut (frame_closed z cont eq_refl Tz))as Tl.
refine(frame_closed last _ _ Tl);reflexivity.
Qed.

Lemma transaction_trace_invariant (s t:state 64 F)ds js:
mapped start ->block_transactions s t ds js ->reached Qz1d.entry_call start tx_loop s ->
lower<=clock t ->invariant s ->invariant t.
Proof.
intros M Trace;induction Trace;intros At Cut Head;[exact Head|].
match goal with G:enters_loop _ _=true,R:evaluate(tx_iteration,dec_clock s)=(None,u),
T:block_transactions u t _ _ |- _=>
destruct(loop_enters_children _ _ _ _ At G R)as(Iter & Next);
pose proof(transaction_trace_clock _ _ _ _ T)as C;
apply IHTrace;[exact Next|exact Cut|];
exact(transaction_iteration_invariant (dec_clock s) u M Iter R ltac:(lia)
(frame_closed s (dec_clock s) eq_refl Head))end.
Qed.

Theorem transaction_loop_invariant (s t:state 64 F):
mapped start ->reached Qz1d.entry_call start tx_loop s ->
evaluate(tx_loop,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Head;destruct(source_work_total statement_steps tx_loop s)as(k & K).
destruct(proj2(tx_loop_run _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) Run K)eq_refl)as(ds & js & Trace & _).
exact(transaction_trace_invariant s t ds js M Trace At Cut Head).
Qed.
End TransactionTrace.
End Qz14f6.

Module Qz14f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Definition decoder_catalog_names:=Eval vm_compute in call_closure 5000 [] [strlit "decode_transaction"].
Definition decoder_catalog_callee f:=existsb(fun k=>bool_decide(k=f))decoder_catalog_names.
Definition decoder_catalog_globals:=[strlit "bs";strlit "bo";sk_key;strlit "journal";strlit "journal_cap";
strlit "bal_key_buf";strlit "bal_accounts";builder_index_name false].
Example checked_decoder_catalog_globals:
forallb(fun k=>forallb(Qz2f5.entry_ok k decoder_catalog_callee)(functions guestAst) &&
keeps_key k decoder_catalog_callee tx_decoder_body)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Theorem decoder_catalog_older {F}(start s t:state 64 F)lower v hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->reached Qz1d.entry_call start tx_decoder_body s ->
heap_ptr_at s hp ->88<=w2n hp ->evaluate(tx_decoder_body,s)=(Some(panSem.Return v),t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top /\w2n top<=w2n heap_limit /\older_words s t hp /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B U P Cut At H Low Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ refine(paired_source_arena decoder_entry_observer start s tx_decoder_body lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base & fp & sp & (Heap & Fp & Sp) & Order).
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
assert(Ptr:arena_pointers s hp fp sp)by(exact(conj H(conj Fp Sp))).
assert(Word:forall a,w2n a+8<=w2n hp ->
exists top,arena_pointers t top fp sp /\ordered_arenas top fp sp /\w2n hp+400<=w2n top /\memory t a=memory s a)
by(intros a Fit;exact(decoder_prior_word s t hp fp sp v a Ms Ptr Order Fit Run)).
assert(Spare:w2n(n2w 0:word 64)+8<=w2n hp)by(change(w2n(n2w 0:word 64))with 0;lia).
destruct(Word(n2w 0)Spare)as(top & Post & Ord & Grow & _).
assert(Top:w2n top<=w2n heap_limit).
{ change(w2n top<=scratchStart);exact(proj1(proj2 Ord)). }
exists top;split;[exact(proj1 Post)|split;[lia|split;[exact Top|split]]].
- intros a _ Fit;destruct(Word a Fit)as(other & _ & _ & _ & W);exact W.
- intros k In;pose proof checked_decoder_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys k In);apply Bool.andb_true_iff in Keys as(C & K).
exact(run_keeps_key _ _ C (tx_decoder_body,s)(proj1 Ms)K _ _ Run).
Qed.

Import Qz14f3 Qzd46 Qz9ec Qzd57 Qzd59 Qz7f Qz67b Qz183 Qzdb Qzd54 Qz14ef.
Definition block_payload_words {F}(s:state 64 F)pl rows n bs:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl /\w2n pl+64<=w2n bs /\
sourceBase<=w2n rows /\w2n rows+44*w2n n<=w2n bs /\gas_cell s pl 48=Word rows /\gas_cell s pl 56=Word n.

Definition prior_withdrawal_catalog {F}(s:state 64 F)bo arr pl rows n bs cell:=
block_payload_words s pl rows n bs /\(exists idx,journal_output_state s bo arr idx) /\indexed_block_tables s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
catalog_directory s hp directory parts records zones /\
block_catalog_views s hp bs parts records zones /\
catalog_address_floor directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(block_key_address bs)+64<=w2n arr+128 /\
catalog_protected_region parts records zones bs 80 /\
catalog_protected_region parts records zones cell 8 /\
catalog_protected_region parts records zones keybuf 64 /\
catalog_protected_region parts records zones (block_key_address bs)52.

Theorem prior_withdrawal_catalog_framed {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep Keys
((Bs & PlLow & PlEnd & RLo & REnd & Rows & N) & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
unfold heap_ptr_at in H,P.
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Header:88<=w2n bs /\w2n bs+80<=w2n hp)by(lia).
assert(WordField:forall base off,88<=w2n base ->w2n base+off+8<=w2n hp ->
w2n base+off<w2n bs+56 \/w2n bs+72<=w2n base+off ->
gas_cell t base off=gas_cell s base off).
{ intros base off Low End Safe;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(KeyIndex:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
assert(KeyLog:FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
assert(KeyBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf"))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
assert(KeyBs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto).
split.
- split;[now rewrite KeyBs|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;rewrite WordField by lia;assumption.
- split;[|split].
+ destruct Journal as(h0 & key & log & bs0 & tab & H0 & Sk & J & Cap & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
exists idx,top,key,log,bs0,tab;split;[exact P|].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Sk|].
split;[now rewrite KeyLog|split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Cap|]].
split;[exact Low|split;[exact Before|split;[exact End|split;[exact Gap|split]]]].
* assert(OutRegion:journal_output_regions key log bo arr bo 72)by(left;right;left;auto).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Read))))) bo 72 OutRegion)as OutApart.
pose proof(proj1 Read)as BRead;rewrite Bs in BRead;injection BRead as Eq;subst bs0.
unfold segment_apart in OutApart.
destruct Out as(Bo & Width & (q & HQ & Alloc) & Fields);rewrite H in HQ;injection HQ as <-.
assert(BoLow:88<=w2n bo)by(lia).
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split]].
-- exists top;split;[exact P|lia].
-- intros off val In;destruct(Fields off val In)as(Fit & Mem & Value).
assert(Offset:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Fit|split;[now rewrite Dom|rewrite WordField by lia;exact Value]].
* apply(enlarge_block_cap t hp top bs0 tab _);[|exact(proj1 Span)].
apply(block_table_fields_frame s t hp bs0 tab _ Read KeyBs Dom Byte).
pose proof Read as(B & _ & FloorBs & _).
rewrite Bs in B;injection B as <-.
intros a Lower EndAddr;apply Keep;lia.
+ exact(framed_indexed_block_tables s t hp top bs (proj1 Span)Dom Byte Keep Header KeyIndex
pl rows n bo arr H P KeyLog KeyBuf Index).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte P
(proj1 Span)(or_introl eq_refl) _ _).
-- apply Keys;unfold decoder_catalog_globals;cbn[List.In];tauto.
-- intros base size Part a (Begin & End).
pose proof(directory_piece_bounds s hp directory parts records zones Dir base size Part)as(Low & _ & Last).
pose proof(catalog_pieces_apart s hp directory parts records zones bs 80 (proj2(proj2(proj2(proj2(proj2 Dir)))))
(proj1 Block)(proj1(proj2 Block))(proj2(proj2 Block))base size Part)as Apart.
unfold segment_apart in Apart;apply Keep;lia.
* split.
-- exact(framed_block_catalog_views s t hp top bs (proj1 Span)Dom Byte Keep Header KeyIndex
pl rows n bo arr parts records zones H Index Views).
-- split;[exact Address|split;[lia|split;[now rewrite KeyBuf|auto]]].
Qed.

Lemma prior_withdrawal_catalog_older {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep.
apply(prior_withdrawal_catalog_framed s t bo arr pl rows n bs cell hp top M H P Span Dom Byte).
intros a L U _;exact(Keep a L U).
Qed.

Theorem decoder_prior_withdrawal_catalog {F}(start s t:state 64 F)lower v bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->reached Qz1d.entry_call start tx_decoder_body s ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return v),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof Catalog as(_ & _ & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _ & _ & Range & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(decoder_catalog_older start s t lower v hp M B U P ltac:(lia) At (proj1 Dir) ltac:(lia) Run)
as(top & Ptr & Grow & Limit & Words & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exact(prior_withdrawal_catalog_older s t bo arr pl rows n bs cell hp top Ms
(proj1 Dir)Ptr(conj Grow Limit)D Byte Words Keys Catalog).
Qed.

Lemma prior_withdrawal_catalog_frame {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->state_frame t=state_frame s ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M Frame Catalog.
pose proof Catalog as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h & key & log & owner & tab & H & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H,H';rewrite H' in H,Alloc;injection Alloc as <-.
assert(Globals:globals t=globals s)by(exact(f_equal globals Frame)).
apply(prior_withdrawal_catalog_older s t bo arr pl rows n bs cell hp hp M H'
ltac:(unfold heap_ptr_at;now rewrite Globals) (conj(N.le_refl _)(proj2 Range))
(f_equal memaddrs Frame)(f_equal be Frame)).
- intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
- intros k _;now rewrite Globals.
- exact Catalog.
Qed.
Import Qz14f6 Qz1c7 Qz1a2.
Theorem transaction_loop_withdrawal_catalog {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall en last v,reached Qz1d.entry_call start tx_body en ->
evaluate(tx_body,en)=(Some(panSem.Return v),last) ->lower<=clock last ->
prior_withdrawal_catalog en bo arr pl rows n bs cell ->
prior_withdrawal_catalog last bo arr pl rows n bs cell) ->
reached Qz1d.entry_call start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->lower<=clock t ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M B U P Tx At Run Cut Catalog.
set(inv:=fun u:state 64 F=>mapped u /\prior_withdrawal_catalog u bo arr pl rows n bs cell).
assert(Frame:forall u v,state_frame v=state_frame u ->inv u ->inv v).
{ intros u v Eq (Mu & C);split.
- change(mapped(state_frame v));now rewrite Eq.
- exact(prior_withdrawal_catalog_frame u v bo arr pl rows n bs cell Mu Eq C). }
assert(Decode:forall u v ret,reached Qz1d.entry_call start tx_decoder_body u ->
evaluate(tx_decoder_body,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time (Mu & C);split;[exact(mapped_preserved _ _ _ _ Eval Mu)|].
exact(decoder_prior_withdrawal_catalog start u v lower ret bo arr pl rows n bs cell M B U P Time Site Eval C). }
assert(Body:forall u v ret,reached Qz1d.entry_call start tx_body u ->
evaluate(tx_body,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time (Mu & C);split;[exact(mapped_preserved _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time C)]. }
exact(proj2(transaction_loop_invariant inv Frame start lower Decode Body s t M At Run Cut
(conj(path_mapped _ _ _ _ M At)Catalog))).
Qed.

Import Qzcff Qz9b5 Qz14a5 Qz996.
Example checked_fresh_catalog_globals:
forallb(fun k=>forallb(Qz2f5.entry_ok k fresh_index_routines)(functions guestAst) &&
keeps_key k fresh_index_routines Qz996.fresh_tx_call)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Theorem fresh_call_prior_withdrawal_catalog {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(fresh_call_block_frame start s t lower M B At U P ltac:(lia) Run)
as(hp & H & Ts & _ & Dom & Byte & Keep).
destruct(fresh_record_geometry start s t M B At Run)as(owner & top & _ & _ & Tx & Ptr & _ & Range & _).
rewrite Ts in Tx;injection Tx as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(prior_withdrawal_catalog_older s t bo arr pl rows n bs cell hp top Ms H Ptr ltac:(lia) Dom Byte Keep);[|exact Catalog].
intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C & K).
exact(run_keeps_key _ _ C (Qz996.fresh_tx_call,s)(proj1 Ms)K _ _ Run).
Qed.
End Qz14f7.

Module Qz14f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz1440.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Theorem block_mark_from_peer_for_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr cell pins ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->pinned_sources s tx pins ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Floor Before Offsets Pins Addr Fit Query Run.
pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(active_block_peer_set en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Me Ge Member Se T K V Fit Q Body)as(New & Words & Counts).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros a Own;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;change(memory fin a=memory en a).
destruct Own as[->|[->|(off & tab & I & [->| ->])]].
- apply(Words(n2w 88)(w2n bs+80-88));[left;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- apply(Words tx 72);[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- pose proof(transaction_offset_room off(Offsets off tab I))as FitOff.
apply(Words tx 72);[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(Counts off tab);[exact(Offsets off tab I)|].
change(gas_cell(state_frame en)tx off=Word tab);rewrite Entry;exact(proj2(proj1(Pins off tab I))).
Qed.
End Qz14f8.

Module Qz14f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz2f4 Qz942 Qz5f7 Qz659 Qz2b7 Qz13e6 Qz1a3.
Open Scope N_scope.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Local Abbreviation account_body := (function_body guestFn_get_pre_tx_account).
Local Abbreviation mark_body := (function_body guestFn_record_pre_state_read).
Local Abbreviation setter := (function_body guestFn_htab_set).
Local Abbreviation witness := (function_body guestFn_ws_get_account_optional).
Definition index_family := Eval vm_compute in (call_closure 5000 [] [strlit "idx_start_account"]).
Definition in_index_family (f:funname) := existsb (fun g=>bool_decide(g=f)) index_family.





Section Index.
Context {F:Type}(start:state 64 F)(a:word 64).
Hypothesis Code:code start=guest_table.
Definition index_writer_word (p:prog 64):=forall u v rv,
reached index_body start p u ->evaluate(p,u)=(Some(panSem.Return rv),v) ->memory v a=memory u a.
Hypothesis SetterKeeps:index_writer_word setter.
Hypothesis Read:index_writer_word witness.











End Index.
End Qz14f9.

Module Qz14fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz1d Qz17 Qz22 Qz2ff Qz162 Qz4b Qz634 Qz5f9 Qz2f4 Qz5da Qzd0d Qzd19 Qz9b7 Qz9e3 Qz436 Qz60f Qz2f5 Qz9ff Qz14f9 Qz13e6.
Open Scope N_scope.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition witness_binding(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Example index_witness_checked:
forallb(excluded_entry witness_binding Qz5da.writer_family)(functions guestAst)=true /\
witness_binding after_block_read=true /\output_tail_floor_check index_body=true /\
forallb(Qz2f5.entry_ok nibble_key in_index_family)(functions guestAst)=true /\
keeps_key nibble_key in_index_family index_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz14fa.

Module Qz14fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Theorem prior_account_from_peer_for_rows input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib cell pins lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder /\forall a,pinned_word tx cell pins a ->memory(state_frame t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(block_mark_from_peer_for_rows en fin bs pl rows n bo arr tx log builder addr cell pins val
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))
ltac:(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G) Low Prior Off
ltac:(change(pinned_sources(state_frame en)tx pins);rewrite Eq;exact Pin) Arg Fit
ltac:(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query) Mark)as(New & Keep).
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
assert(Pb:pinned_sources before tx pins).
{ change(pinned_sources(state_frame before)tx pins);rewrite Back;change(pinned_sources fin tx pins).
apply(pinned_sources_frame en fin tx cell pins);[change(pinned_sources(state_frame en)tx pins);rewrite Eq;exact Pin|exact(proj1(evaluate_invariants _ _ _ _ Mark))|exact Keep]. }
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof(withdrawal_group_witness_return input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb ltac:(lia) U P Gb ltac:(lia) Read Time)as Gl.
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gl|].
pose proof Gb as(hp & xs & ys & H & Al & Max & BL & TL & _).
intros a Owned;destruct(pinned_heap_interval_for_rows before bs pl rows n bo arr tx log builder hp cell pins Gb H Low Prior ltac:(lia) Off
(fun off tab I=>proj2(proj1(Pb off tab I))) a Owned)as(Old & Room).
pose proof(witness_word_kept before last a rv (path_code _ _ (proj1 M) _ _ Full)
(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max Room Nb ltac:(lia) ltac:(lia) U P Read Time) Read)as W.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(state_frame before)a=memory en a);rewrite Back;exact(Keep a Owned).
Qed.
End Qz14fb.

Module Qz14fc.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Definition scoped_prior_item {F}(at_item now:state 64 F)bs pl rows n bo arr tx log builder aw:=
memaddrs at_item=memaddrs now /\gas_cell now tx 16=Word aw /\
forall hp old fresh r,List.Forall2(represents_block_row now bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row now tx)tx_rows fresh ->instance_group now hp(plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r fresh ->table_address r=aw ->forall b len a,instance_segments r b len ->contained_word b len a ->memory at_item a=memory now a.
Theorem scoped_item_key {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:
scoped_transaction_tables now bs pl rows n bo arr tx log builder ->
scoped_prior_item at_item now bs pl rows n bo arr tx log builder aw ->
has_word at_item(strlit "t")aw ->has_word at_item(strlit "ordinal")ordinal ->
evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\scoped_transaction_key_words now bs pl rows n bo arr tx log builder addr 20.
Proof.
intros G (Dom & Field & Frame) T I Run.
assert(From:forall hp old fresh,List.Forall2(represents_block_row now bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row now tx)tx_rows fresh ->instance_group now hp(plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
w2n addr+20<=dimword 64 /\forall x,query_words addr 20 x ->exists r b len,List.In r fresh /\instance_segments r b len /\contained_word b len x).
{ intros hp old fresh B Tx Gr;set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(right;left;reflexivity).
destruct(row_binding_member now tx _ fresh row Tx Member)as(xs & r & ys & Eq & (_ & Ptr) & Size & _).
change(gas_cell now tx 16=Word(table_address r))in Ptr;rewrite Field in Ptr;injection Ptr as Id.
assert(R:List.In r fresh)by(rewrite Eq;apply in_elt).
assert(In:List.In r(old++fresh))by(apply in_or_app;auto).
pose proof(group_member_source_view now hp r (proj1(proj1 Gr r In)) at_item Dom
(Frame hp old fresh r B Tx Gr R (eq_sym Id)))as Classified.
destruct(classified_item_return at_item finish (table_address r) ordinal _ _ ltac:(now rewrite <-Id) I Classified Run)as[Bad|(key & v & Match & Fit & Words)];[discriminate Bad|].
injection Match as A V;subst key;change(table_bytes r=20)in Size;rewrite Size in Fit,Words.
split;[exact Fit|intros x Q;destruct(Words x Q)as(b & len & Seg & Cell);exists r,b,len;auto]. }
split;[destruct G as(h & xs & ys & _ & _ & _ & _ & _ & _ & _ & B & Tx & _ & Gr & _);exact(proj1(From h xs ys B Tx Gr))|].
intros hp old fresh B Tx Gr;exact(proj2(From hp old fresh B Tx Gr)).
Qed.
Definition prior_transaction_item {F}(item now:state 64 F)bs pl rows n bo arr tx log builder:=
scoped_prior_item item now bs pl rows n bo arr tx log builder.
Theorem transaction_item_key {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:
active_block_transaction_tables now bs pl rows n bo arr tx log builder ->
prior_transaction_item at_item now bs pl rows n bo arr tx log builder aw ->
has_word at_item(strlit "t")aw ->has_word at_item(strlit "ordinal")ordinal ->
evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\transaction_key_words now bs pl rows n bo arr tx log builder addr 20.
Proof. exact(scoped_item_key at_item finish now bs pl rows n bo arr tx log builder aw ordinal addr value). Qed.
End Qz14fc.

Module Qz14fd.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz2b8 Qz2b7 Qz39b Qz46b Qz5ed Qz5f6 Qz5f5 Qz8c Qze5 Qz1a3.

Import Qz50 Qz5f7.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Lemma nullary_call_frame {F} (s t : state 64 F) name body :
FLOOKUP (code s) name = Some ([],(body,One)) ->
evaluate (Call (Some (None,None)) name [],s) = (None,t) ->
exists u v,
reached (Call (Some (None,None)) name []) s body (set_locals FEMPTY (dec_clock s)) /\
evaluate (body,set_locals FEMPTY (dec_clock s)) = (Some (panSem.Return v),u) /\
state_frame t = state_frame u /\clock t=clock u.
Proof.
intros Decl Run.
assert (Lookup : lookup_code (code s) name ([] : list (panSem.v 64)) = Some (body,(FEMPTY,One))).
{ unfold lookup_code. rewrite Decl.
cbn [list.LENGTH list.ZIP List.map fst snd].
assert (Distinct : list.LIST_REL (fun (arg : varname * shape) (value : panSem.v 64) => snd arg = shape_of value) [] []) by constructor.
now rewrite (proj2 (bool_decide_spec _) Distinct). }
destruct (ordinary_call_exit _ _ _ _ _ Run Logic.I)
as (vs & p & ls & sh & v & u & Args & Found & Body & _ & ->).
change (Some [] = Some vs) in Args. injection Args as <-.
rewrite Lookup in Found. injection Found as <- <- <-.
assert (Clock : clock s <> 0%N).
{ intro Zero. rewrite evaluate_eqn in Run.
cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite Lookup, Zero in Run. discriminate. }
exists u,v. split; [|split; [exact Body|split;reflexivity]].
eapply reached_child; [apply reached_root|].
apply (called_run _ _ _ _ _ _ One). exists []. auto.
Qed.
Theorem returning_merge_stages {F}(s t:state 64 F):
code s=guest_table ->evaluate(system_incorporate_call,s)=(None,t) ->
exists build next en z val,reached system_incorporate_call s builder_incorporation_call build /\
evaluate(builder_incorporation_call,build)=(None,next) /\state_frame build=state_frame s /\
reached system_incorporate_call s merge_body en /\state_frame en=state_frame next /\
evaluate(merge_body,en)=(Some(panSem.Return val),z) /\state_frame t=state_frame z /\clock t=clock z.
Proof.
intros C Run;destruct(nullary_call_frame s t (strlit "incorporate_tx_into_block") _ ltac:(rewrite C;exact incorporated_lookup) Run)
as(fin & rv & Site & Body & End & Time).
rewrite incorporation_body_exact in Site,Body.
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit builder_incorporation_call eq_refl) Body)as(next & Build & Tail).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit merge_incorporation_call eq_refl) Tail)as(last & Merge & Return).
rewrite(return_zero_state _ _ _ Return)in End,Time.
change(state_frame t=state_frame last)in End;change(clock t=clock last)in Time.
assert(At:reached system_incorporate_call s merge_incorporation_call next).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Build]|apply seq_left_run]. }
destruct(nullary_call_frame next last (strlit "merge_tx_into_block") merge_body ltac:(rewrite(path_code _ _ C _ _ At);exact merge_root_decl) Merge)
as(z & val & In & Eval & Final & Cl).
exists(set_locals FEMPTY(dec_clock s)),next,(set_locals FEMPTY(dec_clock next)),z,val.
split;[eapply reached_child;[exact Site|apply seq_left_run]|split;[exact Build|split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ At In)|split;[reflexivity|split;[exact Eval|split;congruence]]]]]].
Qed.
End Qz14fd.

Module Qz14fe.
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
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Import Qz1437 Qz659 Qz5f7 Qz8c Qz464 Qz9b4.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1438 Qz143d Qz6b0 Qz889 Qzd74 Qz67b Qz46 Qz2a0 Qz8c Qz2f5.
Import Qz146a Qz146b Qz146c Qz49 Qz191 Qz3d Qz1469 Qz9dc Qz65c.
Import Qz5f6 Qz50 Qz14fd Qz146d Qz148f Qz148e Qz465.
Theorem builder_account_and_storage_stages {F}(s t:state 64 F):
code s=guest_table -> evaluate(builder_incorporation_call,s)=(None,t) ->
exists b mid,reached builder_incorporation_call s (While outer_guard account_scan_body)b /\
state_frame b=state_frame s /\evaluate(While outer_guard account_scan_body,b)=(None,mid) /\
reached builder_incorporation_call s storage_outer_tail mid /\
(withdrawal_empty_outer mid ->state_frame t=state_frame mid) /\
exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\clock t=clock last.
Proof.
intros C Run.
destruct(nullary_call_frame s t (strlit "update_builder_from_tx") builder_program ltac:(rewrite C;exact builder_decl) Run)as(final & ret & At & Eval & Last & Clock).
rewrite builder_entry_shape in At,Eval;unfold builder_after_index in At,Eval.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Eval)as(ix & u & _ & A1 & R1 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 R1)as(aw & v & _ & A2 & R2 & ->).
rewrite account_scan_shape in A2,R2;unfold after_account_count in A2,R2.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 R2)as(cap & z & _ & A3 & R3 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A3 R3)as(i & last & _ & A4 & R4 & ->).
lazymatch type of R4 with evaluate(_,?st)=_=>set(b:=st)in * end.
rewrite evaluate_eqn in R4;cbn[evaluate_body]in R4;rewrite fix_clock_evaluate in R4.
destruct(evaluate(While outer_guard account_scan_body,b))as[[r|]mid]eqn:Loop in R4.
{ pose proof(byte_flow_sound (While outer_guard account_scan_body) eq_refl _ _ _ Loop)as Bad;injection R4 as -> <-;exact(False_rect _ Bad). }
assert(Here:reached builder_incorporation_call s (While outer_guard account_scan_body)b)by(eapply reached_child;[exact A4|apply seq_left_run]).
exists b,mid;split;[exact Here|split;[reflexivity|split;[exact Loop|split;[eapply reached_child;[exact A4|apply seq_right_run;exact Loop]|]]]].
split.
- intros(tx & tab & Ts & Slot & Zero);rewrite Last;change(state_frame last=state_frame mid).
exact(empty_builder_storage_frame mid last tx tab ret Ts Slot Zero R4).
- exists last,ret;exact(conj R4(conj Last Clock)).
Qed.

Theorem withdrawal_builder_account_stages {F}(s t:state 64 F):
code s=guest_table -> evaluate(builder_incorporation_call,s)=(None,t) ->
exists b mid,reached builder_incorporation_call s (While outer_guard account_scan_body)b /\
state_frame b=state_frame s /\evaluate(While outer_guard account_scan_body,b)=(None,mid) /\
reached builder_incorporation_call s storage_outer_tail mid /\
(withdrawal_empty_outer mid ->state_frame t=state_frame mid).
Proof.
intros C Run.
destruct(builder_account_and_storage_stages s t C Run)as(b & mid & Reach & Frame & Loop & Tail & Empty & _).
exists b,mid;exact(conj Reach(conj Frame(conj Loop(conj Tail Empty)))).
Qed.
End Qz14fe.

Module Qz14ff.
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
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Import Qz1437 Qz659 Qz5f7 Qz8c Qz464 Qz9b4.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1438 Qz143d Qz6b0 Qz889 Qzd74 Qz67b Qz46 Qz2a0 Qz8c Qz2f5.
Import Qz146a Qz146b Qz146c Qz49 Qz191 Qz3d Qz1469 Qz9dc Qz65c.
Import Qz5f6 Qz50 Qz14fd Qz146d Qz148f Qz148e Qz465.
Import Qz154 Qz65a Qz14fe Qz659.
Lemma account_scan_writer_calls {F} root (s:state 64 F) P:
code s=guest_table ->returning_frame_calls root s P (listed_builder_call withdrawal_account_changes) ->
returning_frame_calls root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Live). }
unfold listed_builder_call in Reader;apply existsb_exists in Reader as(name & In & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name [strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:state_frame fin=state_frame en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item);exact(pure_frame (function_body guestFn_htab_item) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_memeq);exact(comparison_preserves_frame en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq);exact(pure_frame (function_body guestFn_u256_eq) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
Qed.
End Qz14ff.
