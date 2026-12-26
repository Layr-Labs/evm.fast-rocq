From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0001 ProofBatch0020 ProofBatch0006 ProofBatch0026 ProofBatch0002 ProofBatch0038 ProofBatch0013 ProofBatch0036 ProofBatch0004 ProofBatch0041 ProofBatch0011 ProofBatch0012 ProofBatch0035 ProofBatch0010 ProofBatch0042 ProofBatch0094 ProofBatch0033 ProofBatch0023 ProofBatch0024 ProofBatch0025 ProofBatch0021 ProofBatch0022 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0018 ProofBatch0031 ProofBatch0007 ProofBatch0040 ProofBatch0052 ProofBatch0086 ProofBatch0075 ProofBatch0074 ProofBatch0039 ProofBatch0046 ProofBatch0058 ProofBatch0076 ProofBatch0044 ProofBatch0009 ProofBatch0072 ProofBatch0059 ProofBatch0060 ProofBatch0045 ProofBatch0053 ProofBatch0050 ProofBatch0055 ProofBatch0069 ProofBatch0049 ProofBatch0054 ProofBatch0048 ProofBatch0071 ProofBatch0067 ProofBatch0043 ProofBatch0034 ProofBatch0051 ProofBatch0078 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0047 ProofBatch0068 ProofBatch0089 ProofBatch0088 ProofBatch0085 ProofBatch0073 ProofBatch0077 ProofBatch0080 ProofBatch0082 ProofBatch0056 ProofBatch0061 ProofBatch0079 ProofBatch0070 ProofBatch0091 ProofBatch0066 ProofBatch0084 ProofBatch0057 ProofBatch0081 ProofBatch0062 ProofBatch0093 ProofBatch0083 ProofBatch0063 ProofBatch0092 ProofBatch0090 ProofBatch0064 ProofBatch0087.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.

Module Qz2200.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Qz745 Qz3e.
Import Qz746 Qz74a Qz750 Qz159 Qz4be Qz7e Qz4bf Qz4b Qz162.
Local Opaque evaluate.

(* Key-predicate versions of the address-array copy invariants: every decoded row key and every filled slot satisfies P. *)
Definition keyed_rows {F}(s:state 64 F)(records:word 64)(n:N)(P:word 64->Prop):=
forall j,j<n ->exists k,memory s(indexed_word records(n2w j)24)=panSem.Word k /\P k.
Definition keyed_slots {F}(s:state 64 F)(array:word 64)(count:N)(P:word 64->Prop):=
forall j,j<count ->exists k,memory s(indexed_word array(n2w j)8)=panSem.Word k /\P k.

Lemma keyed_rows_frame {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(P:word 64->Prop):
decoded_address_inputs s tx records array tab n ->keyed_rows s records n P ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->keyed_rows t records n P.
Proof.
intros(_ & _ & Rows) K Keep j J;destruct(K j J)as(k & M & Pk);exists k;split;[|exact Pk].
rewrite Keep;[exact M|exact(proj1(Rows j J))].
Qed.

Lemma keyed_slots_extend {F}(s t:state 64 F)(tab array:word 64)(j:N)(key:word 64)(P:word 64->Prop):
w2n array+(j+1)*8<=w2n tab ->keyed_slots s array j P ->P key ->
memory t(indexed_word array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>indexed_word array(n2w j)8 ->memory t cell=memory s cell) ->
keyed_slots t array(j+1)P.
Proof.
intros End Old Pk W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(array_slot_number array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne];[exists key;auto|].
destruct(Old i ltac:(lia))as(k & V & K);exists k;split;[|exact K].
rewrite Keep;[exact V|intro Eq;pose proof(array_slot_number array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.

Theorem keyed_row_copies {F}(s t:state 64 F)(tx records array tab:word 64)(n j:N)(P:word 64->Prop):
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
decoded_address_inputs s tx records array tab n ->keyed_rows s records n P ->keyed_slots s array(j+1)P ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(address_row_body,s)=(None,t) ->
keyed_rows t records n P /\keyed_slots t array(j+2)P.
Proof.
intros T A I Rows KR KS J Room Run;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & _ & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
destruct(KR j J) as(key & Cell & Pk).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(W & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(keyed_rows_frame s u tx records array tab n P (conj C(conj Low All)) KR Below)|].
replace(j+2)with((j+1)+1)by lia;exact(keyed_slots_extend s u tab array(j+1)key P ltac:(lia) KS Pk W Frame).
Qed.

Theorem keyed_address_loop {F}(tx records array tab:word 64)(n:N)(P:word 64->Prop):forall j(s t:state 64 F),
has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
bounded_address_array s tab array(j+1) ->keyed_slots s array(j+1)P ->
evaluate(listed_address_loop,s)=(None,t) ->bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t A I Nl J Room Rows Old OldK Run.
assert(Fit:w2n tab<18446744073709551616) by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64) by(change(INT_MIN 64) with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i) by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia).
change(evaluate(While listed_address_guard address_row_body,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (listed_address_test s j n (Cast _ J)(Cast n ltac:(lia)) J Small I Nl) in Run.
destruct(N.ltb_spec j n) as[Lt|Done] in Run.
2:{ cbn in Run;injection Run as <-;replace n with j by lia;exact(conj Old OldK). }
destruct Rows as[Z|(T & Rows & KR)];[lia|].
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(address_row_body,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row) as Ex;destruct r;try discriminate;contradiction. }
destruct(address_row_copies (dec_clock s) u tx records array tab n j T A I Rows Old Lt Room Row) as(Ru & Bu & Iu).
destruct(keyed_row_copies (dec_clock s) u tx records array tab n j P T A I Rows KR OldK Lt Room Row) as(KRu & KSu).
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") address_row_body eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:has_word u(strlit "al_addrs")array) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:has_word u(strlit "nal")(n2w n)) by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "nal") address_row_body eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row) as Dec;change(clock u<=clock s-1) in Dec.
replace(j+2) with(j+1+1) in Bu,KSu by lia.
exact(IH(clock u) ltac:(lia) (j+1) u eq_refl t Au Iu Nu ltac:(lia) Room(or_intror(conj Tu(conj Ru KRu))) Bu KSu Run).
Qed.

(* the address builder with the key predicate: the beneficiary key and the decoded row keys reach every slot *)
Theorem keyed_copied_address_array {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
has_word s(strlit "al_addrs")array ->has_word s(strlit "nal")(n2w n) ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->
w2n key+27<=w2n tab ->P key ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->
bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros A Nl Be Cell Low Pk Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(first_address_initialized s u tab array be key A Be Cell ltac:(lia) Low Put) as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Put) as(W0 & Keep).
assert(Z0:indexed_word array(n2w 0)8=array) by(unfold indexed_word;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
assert(FirstK:keyed_slots u array 1 P).
{ apply(keyed_slots_extend s u tab array 0 key P ltac:(lia));[intros j J;lia|exact Pk|rewrite Z0;exact W0|rewrite Z0;exact Keep]. }
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a) by(intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Ru:n=0 \/ has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array tab n /\keyed_rows u records n P).
{ destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
split;[unfold has_word;rewrite Lu;exact T|split;[exact(decoded_address_frame s u tx records array tab n Rs Below)|exact(keyed_rows_frame s u tx records array tab n P Rs KR Below)]]. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
apply(keyed_address_loop tx records array tab n P 0 st last);
[apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]|apply bind_same|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]|
apply N.le_0_l|exact Room| |exact First|exact FirstK|exact E] end.
destruct Ru as[Zr|(T & Rs & KR)];[left;exact Zr|right;split;[|split;[exact Rs|exact KR]]].
apply bind_other;[discriminate|apply bind_other;[discriminate|exact T]].
Qed.

Theorem keyed_reserved_addresses {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->
w2n(heap_next array(n2w((n+1)*8)))<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros C H Fit Small Nl Be Cell Low Pk End Rows (q & u & [= <-] & Edge & Path).
destruct(address_array_reserved s u array n C H Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
apply(keyed_copied_address_array u t tx records array tab n be key P);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
split;[unfold has_word;rewrite L,FLOOKUP_UPDATE;exact T|split;[unfold decoded_address_inputs in *;rewrite Mem;exact Rs|unfold keyed_rows in *;rewrite Mem;exact KR]].
Qed.

Import Qz1d Qz1a3 Qz19d Qz17 Qz78e Qz21ff Qz436.
Import Parameters.

(* the key-floor premise at the actual address-array allocation: the beneficiary key and, for a positive count, every decoded row key *)



Lemma decoded_inputs_mono {F}(s:state 64 F) tx records array tab tab' n:
decoded_address_inputs s tx records array tab n ->w2n tab<=w2n tab' ->decoded_address_inputs s tx records array tab' n.
Proof.
intros(C & Low & Rows) Le;split;[exact C|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B & k & K & L);split;[exact B|exists k;split;[exact K|lia]].
Qed.

(* the filled address array at the al_keys binding, with the key predicate on every slot *)
End Qz2200.

Module Qz2201.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305.
Import Qz74e.
Import Qz74f Qz58.
Import Qz745 Qz750.

Import Qz21ff.
Import Qzc8d.
Definition reservation_row_widths {F}(start:state 64 F):=forall s tx n,
reached Qz1d.entry_call start address_array_allocation s ->has_word s(strlit "tx")tx ->
has_word s(strlit "nal")(n2w n) ->0<n ->(n+1)*8<dimword 64 ->
located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n).
End Qz2201.

Module Qz2202.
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
Import Qz1d Qz7e Qz19d Qz2ff Qz17 Qz63 Qz5 Qz3 Qz1 Qz248 Qz4da Qz1dd4 Qz1820 Qz191 Qz17dc Qz21f5 Qz659 Qz9de Qz2f5 Qzfd7 Qz1a3 Qz46 Qz1890 Qz751 Qz750 Qz3c Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz159 Qzdb Qz29e Qz7f Qz4be Qz4bf Qz29f Qz384 Qz60 Qz8ac Qzc8d Qz2201.
Definition access_count_test:=If(Cmp asm.NotEqual(Var Local(strlit "hal"))(panLang.Const(n2w 0)))
(Assign Local(strlit "nal")(header_load(strlit "tx")216)) Skip.
Definition access_flag_binding:=DecCall(strlit "hal")One(strlit "tx_has_access_list")[Var Local(strlit "tx")](Seq access_count_test address_array_allocation).
Definition initial_access_count:=Dec(strlit "nal")One(panLang.Const(n2w 0)) access_flag_binding.
Example access_count_route:unique_route[declaration_tail;binding_tail;seq_second](binding_name "al_addrs")initial_access_count address_array_allocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma zero_decl_edge {F} key body(s t:state 64 F):
child_run(Dec key One(panLang.Const(n2w 0))body)s body t ->t=set_var key(ValWord(n2w 0))s.
Proof. intro E;inversion E;subst;match goal with H:eval _ (panLang.Const _) = _ |- _=>injection H as <- end;reflexivity. Qed.
Theorem reached_access_count {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start address_array_allocation s ->
has_word s(strlit "nal")(n2w 0) \/ exists tx n,has_word s(strlit "tx")tx /\has_word s(strlit "nal")n /\gas_cell s tx 216=panSem.Word n.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ access_count_route C At)as(en & Seen & b & a & [= <-] & D & f & u & [= <-] & Call & q & last & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ C _ _ Seen)as Ce.
pose proof(zero_decl_edge _ _ _ _ D)as ->.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ (proj2 access_count_route) (Ce:code(set_var (strlit "nal") (ValWord(n2w 0)) en)=guest_table) Call)as(pc & ls & rt & val & z & _ & _ & ->).
assert(Ne:access_count_test<>address_array_allocation)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(second_statement_edge access_count_test address_array_allocation _ _ Ne Edge)as Run.
unfold access_count_test in Run;destruct(if_or_skip _ _ _ _ Run)as[(w & _ & _ & SetRun)| ->].
- destruct(assignment_state _ _ _ _ SetRun)as(v & Read & ->);destruct(scalar_load_word _ _ _ Read)as(n & ->).
destruct(local_field_pointer _ _ _ _ Read)as(tx & Tx & Cell).
right;exists tx,n;split;[unfold has_word in Tx|-*;cbn [set_var set_locals locals] in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply bind_same|exact Cell]].
- left;unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2202.

Module Qz2203.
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
Import Qz1d Qz7e Qz19d Qz2ff Qz17 Qz63 Qz5 Qz3 Qz1 Qz248 Qz4da Qz1dd4 Qz1820 Qz191 Qz17dc Qz21f5 Qz659 Qz9de Qz2f5 Qzfd7 Qz1a3 Qz46 Qz1890 Qz751 Qz750 Qz3c Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz159 Qzdb Qz29e Qz7f Qz4be Qz4bf Qz29f Qz384 Qz60 Qz8ac Qzc8d Qz2201.

Import Qz162 Qz391 Qz3d Qz3a1 Qz5f Qz4b Qz745 Qz2202.
Lemma row_start_before_width p j:16<=w2n(row_field p j) ->
w2n(indexed_word p j 24)+16=w2n(row_field p j).
Proof.
intro H;assert(E:indexed_word p j 24=(row_field p j-n2w 16)%w)by(unfold indexed_word,row_field;stack_removeProof.wring).
rewrite E,word_sub_w2n by(apply WORD_LS;exact H);change(w2n(n2w 16:word 64))with 16;lia.
Qed.
Theorem located_access_geometry {F}(s:state 64 F) tx n array:
located_widths s tx ->heap_ptr_at s array ->gas_cell s tx 216=panSem.Word n ->0<w2n n ->
exists p,gas_cell s tx 208=panSem.Word p /\w2n(tx+n2w 208)%w+8<=w2n array /\
w2n n<=123032918 /\forall j,w2n j<w2n n ->w2n(indexed_word p j 24)+8<=w2n array.
Proof.
intros(p & count & ws & Addr & Number & _ & _ & _ & (hp & fp & sp & (H & _) & (_ & Top & _) & TxFit & End) & Low) Hp Num Pos.
rewrite Num in Number;injection Number as <-.
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
change scratchStart with 2952790016 in Top.
assert(Small:w2n n<=123032918).
{ destruct(N.le_gt_cases (w2n n) 123032918)as[Yes|Big];[exact Yes|].
pose proof(End (n2w 0) Pos)as First.
pose proof(End (n2w 123032918) Big)as TooFar.
assert(Step:row_field p (n2w 123032918)=(row_field p(n2w 0)+n2w 2952790032)%w)
by(unfold row_field;stack_removeProof.wring).
rewrite Step,frame_slot_offset in TooFar by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists p;split;[exact Addr|split;[rewrite frame_slot_offset by(pose proof(w2n_lt array);lia);lia|split;[exact Small|]]].
intros j J;pose proof(Low j J)as L;pose proof(End j J)as U;pose proof(row_start_before_width p j ltac:(lia));lia.
Qed.
End Qz2203.

Module Qz2204.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz4b Qz63 Qz194 Qz390 Qz2a5 Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c.
Import Qz39f.
Import Qz18f Qz17e Qz15f Qz14f Qza4 Qz3d ProtectedGlobal Qz3e Qz1 Qz31.
Import Qzc8a Qz3a1 Qz39e Qz2b7.
Import Qzc8c Qzc8b Qzc8d Qz3a6.
Import Qzc8e Qz3ad.
Import Qz2203 Qz2200.

(* located_widths strengthened with the key predicate on every offset-0 row cell *)
Definition located_keys {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
located_widths s tx /\forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.

Lemma row_key_cell_bounds {F}(s:state 64 F) tx p n j:
located_widths s tx ->gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->j<w2n n ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
w2n tx+384<=w2n(indexed_word p(n2w j)24) /\w2n(indexed_word p(n2w j)24)+8<=w2n hp.
Proof.
intros(p' & n' & ws & B & Count & _ & _ & _ & (hp & fp & sp & Ptr & Ok & _ & Region) & Above) P N J.
rewrite P in B;injection B as <-;rewrite N in Count;injection Count as <-.
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Above _ Jw)as A;pose proof(Region _ Jw)as R.
pose proof(row_start_before_width p(n2w j) ltac:(clear -A;lia))as RS.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ok|split;lia]].
Qed.







Lemma same_located_keys {F}(s t:state 64 F) tx P:memory_globals t=memory_globals s ->
located_keys s tx P ->located_keys t tx P.
Proof.
intros MG(L & K);split;[exact(same_located_widths s t tx MG L)|].
unfold keyed_rows,gas_cell in *;rewrite(f_equal fst MG:memory t=memory s);exact K.
Qed.
End Qz2204.

Module Qz2205.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz1dd5 Qz16a0 Qz954 Qz9de Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qz19d Qzcb0 Qz6ca Qz17fd Qz516 Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f Qz46.
Import Qz1dd6 Qz1dd7 Qzd0f Qz972 Qz654 Qz19b Qz659 Qz162 Qz248 Qz4da.
Import Qz1dd9 Qz19e Qz973 Qz1dd8.
Import Qz1dda Qzbe8.
Import Qz1ddb.
Import Qz195 Qz1dd4 Qz21f5 Qz1820 Qz17dc.
Definition nonce_prefix_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "increment_nonce")|_=>false end.
End Qz2205.

Module Qz2206.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz248 Qz4da.
Import Qz46 Qz21f8 Qz751 Qze6d Qz752 Qz1b.
Definition environment_setup_mark(p:prog 64):=match p with
|DecCall k _ f [] (Seq(Store _ (Var Local n)) _)=>bool_decide(k=strlit "te" /\f=strlit "te_new" /\n=strlit "sender")
|_=>false end.
Example environment_after_block:
forallb(cut_entry alloc_output_mark environment_setup_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark environment_setup_mark before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark environment_setup_mark before_block_output environment_allocation=false /\
forallb(excluded_entry environment_setup_mark Qz5da.writer_family)(functions guestAst)=true /\
excludes_site environment_setup_mark Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry environment_setup_mark clear_family)(functions guestAst)=true /\excludes_site environment_setup_mark clear_family clear_output=true /\
environment_setup_mark output_init=false /\environment_setup_mark(Seq clear_output output_tail)=false /\environment_setup_mark environment_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2206.

Module Qz2207.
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
Import Qz1d Qz7e Qz19d Qz2ff Qz17 Qz63 Qz5 Qz3 Qz1 Qz248 Qz4da Qz1dd4 Qz1820 Qz191 Qz17dc Qz21f5 Qz659 Qz9de Qz2f5 Qzfd7 Qz1a3 Qz46 Qz1890 Qz751 Qz750 Qz3c Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition access_count_binding:=match record_store_prefix 6 (strlit "te") 200 transaction_route_mark environment_tail with Some q=>q|None=>Skip end.
Example environment_count_cut:
record_store_prefix 6 (strlit "te") 200 transaction_route_mark environment_tail=Some access_count_binding /\
first_before(binding_name "al_addrs")transaction_route_mark access_count_binding=Some address_array_allocation /\
normal_prefix_effects(binding_name "al_addrs")(returning_tree(fun _=>false)8) access_count_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2207.

Module Qz2208.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz1d Qz7e Qz1565 Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz1820 Qz17dc Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz436 Qz31c Qz60f Qz5f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qz437 Qzdb Qz3a1 Qz22 Qz2ff Qz162 Qz46 Qzbe9 Qzbe7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* the offset-0 key half of located_keys, without the heap location *)
Definition keyed_table {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.







(* reach-only: located_keys at the process_transaction body entry reaches every descriptor_tail state *)



(* reach-only: row keys at descriptor_tail survive to the price binding (admission_binding),
   through the chain checks, the sender allocation, recovery and validation *)
End Qz2208.

Module Qz2209.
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
Import Qz2f4 Qz431 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4bf Qz4b Qz2f9 Qz8c.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz99b Qz192 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz16a0 Qz954 Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qzcb0 Qz6ca Qz17fd Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f.
Import Qz1dd6 Qz1dd7 Qzd0f Qz972 Qz654 Qz19b Qz162.
Import Qz1dd9 Qz19e Qz973 Qz1dd8.
Import Qz1dda Qzbe8.
Import Qz1ddb.

Import Qz21f6 Qz21f7 Qzddd.
Import Qz684 Qz50 Qz21f9.
Import Qz21fa.

Import Qz195 Qz1dd5 Qz4be Qz516.
Import Qz21f8 Qze6d Qz752 Qz1b.
Import Qz2ff Qz17 Qz63 Qz4da Qz1dd4 Qz1820 Qz191 Qz17dc Qz21f5 Qz659 Qz9de Qz2f5 Qzfd7 Qz1a3 Qz46 Qz1890 Qz751 Qz750 Qz1a2.
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Import Base.
Import Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Import Qz19d.
Import Qz659.
Import Qz65a Qz2f4.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import Qz50.
Import finite_map alist.
Import Qz5 Qz3 Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2.
Import Qz34f Qz469.
Import Qz46a Qz46b Qz2c9 Qz195.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qza6 Qz4bb Qz7f Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Import Qzae8 Qz9c3 Qz9c4 Qz67a Qz680 Qz5c5 Qz655 Qz525 Qz183 Qz681 Qz73d Qz6b0 Qz5c7 Qz186 Qz46 Qz5c4 Qz69e.
Import Qzaeb.
Import Qz191 Qz248 Qz7e Qz51.
Import Qz659 Qz9de Qz2f5 Qz1 Qz19d.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz1565 Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz436 Qz31c Qz60f Qz5f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qz437 Qzdb Qz3a1 Qz22 Qz2ff Qz162 Qz46 Qzbe9 Qzbe7.
Import Qz2205 Qz21f8 Qz21fa Qz2206 Qz2207 Qz1ddb Qz1dd4 Qz1890 Qz684 Qze6d Qz2c8 Qz21f5 Qz2208.
Import Qz751 Qz750 Qz1877 Qz1820 Qz17dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition array_mark:=binding_name "al_addrs".
Example array_cut_shapes:
first_before nonce_prefix_mark array_mark after_price_account=Some Qz195.launch_tail /\
first_before(top_edit_mark true)array_mark(after_top_edit false)=Some(top_edit_site true) /\
record_store_prefix 6(strlit "te")200 array_mark environment_tail=Some access_count_binding /\
first_before array_mark array_mark access_count_binding=Some address_array_allocation /\
array_mark admission_binding=false /\array_mark post_price_account=false /\array_mark address_array_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example after_edit_shape:after_top_edit true=Seq Skip environment_allocation /\
environment_allocation=DecCall(strlit "te")One(strlit "te_new")[]environment_tail.
Proof. split;reflexivity. Qed.




Local Abbreviation lookup:=(function_body guestFn_get_account).




Example price_array_shapes:
after_check=Seq Skip post_price_blob /\
post_price_blob=DecCall(strlit "tx_blob_gas_used")One(strlit "calculate_total_blob_gas")[Var Local(strlit "tx")]post_price_account /\
post_price_account=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]after_price_account /\
array_mark post_price_blob=false /\array_mark environment_allocation=false /\
Qz195.launch_tail=top_edit_site false.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* older heap cells above the block output record and below the transaction's heap floor,
   from the price binding to the address-array allocation; reach-only (every call on the
   way returns, the allocation itself is only reached) *)
End Qz2209.

Module Qz220a.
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
Import Qz2f4 Qz431 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4bf Qz4b Qz2f9 Qz8c.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz99b Qz192 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz16a0 Qz954 Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qzcb0 Qz6ca Qz17fd Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f.
Import Qz1dd6 Qz1dd7 Qzd0f Qz972 Qz654 Qz19b Qz162.
Import Qz1dd9 Qz19e Qz973 Qz1dd8.
Import Qz1dda Qzbe8.
Import Qz1ddb.

Import Qz21f6 Qz21f7 Qzddd.
Import Qz684 Qz50 Qz21f9.
Import Qz21fa.

Import Qz195 Qz1dd5 Qz4be Qz516.
Import Qz21f8 Qze6d Qz752 Qz1b.
Import Qz2ff Qz17 Qz63 Qz4da Qz1dd4 Qz1820 Qz191 Qz17dc Qz21f5 Qz659 Qz9de Qz2f5 Qzfd7 Qz1a3 Qz46 Qz1890 Qz751 Qz750 Qz1a2.
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Import Base.
Import Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Import Qz19d.
Import Qz659.
Import Qz65a Qz2f4.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import Qz50.
Import finite_map alist.
Import Qz5 Qz3 Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2.
Import Qz34f Qz469.
Import Qz46a Qz46b Qz2c9 Qz195.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qza6 Qz4bb Qz7f Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Import Qzae8 Qz9c3 Qz9c4 Qz67a Qz680 Qz5c5 Qz655 Qz525 Qz183 Qz681 Qz73d Qz6b0 Qz5c7 Qz186 Qz46 Qz5c4 Qz69e.
Import Qzaeb.
Import Qz191 Qz248 Qz7e Qz51.
Import Qz659 Qz9de Qz2f5 Qz1 Qz19d.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz1565 Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz436 Qz31c Qz60f Qz5f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qz437 Qzdb Qz3a1 Qz22 Qz2ff Qz162 Qz46 Qzbe9 Qzbe7.
Import Qz2205 Qz21f8 Qz21fa Qz2206 Qz2207 Qz1ddb Qz1dd4 Qz1890 Qz684 Qze6d Qz2c8 Qz21f5 Qz2208.
Import Qz751 Qz750 Qz1877 Qz1820 Qz17dc.
Import Qz2209.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the decoded band below a fixed top (the incoming heap at state_fresh_tx): header cells and row keys *)
Definition row_key_band {F}(s:state 64 F)(tx top:word 64):=w2n tx+400<=w2n top /\
forall q n,gas_cell s tx 208=panSem.Word q ->gas_cell s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(indexed_word q(n2w j)24)+8<=w2n top.

Example environment_tx_slot:spine_slot array_mark(strlit "tx")environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.

(* reach-only, from the te_new binding: te_new allocates above the heap pointer and the six te stores
   and the access-count prefix write only the fresh record, so every older word reaches al_addrs *)
Theorem environment_to_array_cell {F}(start e u:state 64 F) a hp:
mapped start ->reached Qz1d.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at e hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->memory u a=memory e a.
Proof.
intros M R9 P9 H9 Lo9 Hi9.
destruct array_cut_shapes as(_ & _ & Rs & Fn3 & _ & _ & N3).
destruct price_array_shapes as(_ & _ & _ & _ & N5 & _).
destruct after_edit_shape as(_ & E10).
pose proof(path_code _ _ (proj1 M) _ _ R9)as Cp.
rewrite E10 in P9,R9;rewrite E10 in N5.
destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ N5 P9)as(pc9 & ls9 & rt9 & v9 & z9 & Ent9 & Run9 & Edge9 & P10).
pose proof Ent9 as(vs9 & _ & L9 & _).
assert(Fn9:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ Cp Fn9 L9)as ->.
destruct(new_environment_heap_prefix(set_locals ls9(dec_clock e))z9 v9 Cp Run9)as(ptr & Pp & -> & Older).
change(heap_ptr_at e ptr)in Pp;unfold heap_ptr_at in Pp,H9;rewrite H9 in Pp;injection Pp as <-.
assert(K9:memory z9 a=memory e a)by(apply Older;[change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia|lia]).
pose proof(reached_child _ _ _ _ _ _ R9 Edge9)as R10.
lazymatch type of P10 with caller_path _ _ _ _ ?st=>set(b10:=st)in * end.
assert(Te:has_word b10(strlit "te")hp)by(unfold b10,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(before_mark_state _ _ _ _ _ P10)as(t11 & Ev11 & MG).
assert(Lt:w2n a<w2n hp)by lia.
assert(Fit:w2n hp+200<dimword 64)by(change(w2n hp+200<18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia).
destruct(record_store_prefix_word _ _ _ _ _ _ Rs b10 t11 hp a (path_mapped _ _ _ _ M R10) Te Lt Fit Ev11)
as(mid & Visit & Tail & _ & _ & Words).
destruct environment_count_cut as(_ & _ & Check12).
destruct(normal_cut_prefix _ _ _ _ Fn3 mid t11 Tail)as(u12 & last & Path12 & Rem & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ R10 Visit))as C11.
assert(No12:returning_cell_calls access_count_binding mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(normal_prefix_word _ _ _ mid a _ _ _ _ C11 (returning_tree_sound _ _ mid a C11 No12 8) Path12 (reached_root _ _) Check12)as K12.
assert(Last:last=u12).
{ assert(Bm:before_mark array_mark address_array_allocation=Skip)by(destruct address_array_allocation;cbn[before_mark];rewrite N3;reflexivity).
rewrite Bm,evaluate_eqn in Rem;cbn[evaluate_body]in Rem;injection Rem as <-;reflexivity. }
subst last.
transitivity(memory t11 a);[exact(f_equal(fun mm=>mm a)(eq_sym(f_equal fst MG)))|].
rewrite Mem,K12,Words;exact K9.
Qed.

Theorem environment_array_keys {F}(start e u:state 64 F) tx top P:
mapped start ->reached Qz1d.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
has_word e(strlit "tx")tx ->keyed_table e tx P ->row_key_band e tx top ->
(exists hp,heap_ptr_at e hp /\w2n top<=w2n hp /\w2n hp<=w2n heap_limit) ->
has_word u(strlit "tx")tx /\keyed_table u tx P.
Proof.
intros M R Pa Tx K(Top & Band)(hp & H & Th & Hl).
assert(Kept:forall a,w2n a+8<=w2n top ->memory u a=memory e a).
{ intros a A;exact(environment_to_array_cell start e u a hp M R Pa H ltac:(lia) Hl). }
split;[unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ Pa environment_tx_slot);exact Tx|].
assert(Hd:forall d,d<=216 ->gas_cell u tx d=gas_cell e tx d).
{ intros d Dd;unfold gas_cell;apply Kept;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
intros q n Bq Bn;rewrite Hd in Bq,Bn by lia.
intros j J;destruct(K q n Bq Bn j J)as(kk & Mk & Pk);exists kk;split;[|exact Pk].
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Band q n Bq Bn (w2n(n2w j:word 64)) Jw)as Bj;rewrite n2w_w2n in Bj.
rewrite(Kept _ Bj);exact Mk.
Qed.
End Qz220a.

Module Qz220b.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz1dd5 Qz16a0 Qz954 Qz9de Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qz19d Qzcb0 Qz6ca Qz17fd Qz516 Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f Qz46.
Import Qz1dd6 Qz1dd7 Qzd0f Qz972 Qz654 Qz19b Qz659 Qz162 Qz248 Qz4da.
Import Qz1dd9 Qz19e Qz973 Qz1dd8.
Import Qzd59 Qzd57 Qz10ab Qz21f6 Qzddd Qzdde Qz162d Qz1418 Qzdd7 Qzdd9 Qzdd8 Qz21f9 Qz50.





Theorem price_journal_and_key {F}(start c:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start admission_binding c ->
lower<=clock c ->FLOOKUP(globals c)(strlit "bo")=Some(ValWord bo) ->
exists key log,w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo /\
forall p u,reached admission_binding c p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M B Prior Saved Root Time Name.
destruct(observed_block_allocation _ _ start c lower admission_after_record M B Prior Saved Root Time)as(b & init & Bo & At & Heap & Path).
rewrite Name in Bo;injection Bo as <-.
destruct(journal_before_block_output start init bo M B At Heap)as(key & log & L & H & Stable).
exists key,log;split;[exact L|split;[exact H|]];intros p u U;exact(Stable _ _ (reached_trans _ _ _ _ _ _ Path U)).
Qed.
End Qz220b.

Module Qz220c.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz684 Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz29d Qz630 Qzfea Qz1a3 Qz2f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qzd59 Qz10ba.
Import Qz3a8 Qz399 Qz684 Qz62f Qz5f Qz5da Qz29d Qz46.
Import Qzd02 Qz10bb Qz10b9 Qzd20.
Import SourceSemantics.
Definition ancestor_one_site(p:prog 64):=match p with panLang.Call _ f [Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)|_=>false end.
Example ancestor_after_block_record:
forallb(cut_entry alloc_output_mark ancestor_one_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark ancestor_one_site before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark ancestor_one_site before_block_output history_ancestor_call=false /\
forallb(excluded_entry ancestor_one_site Qz5da.writer_family)(functions guestAst)=true /\
excludes_site ancestor_one_site Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry ancestor_one_site clear_family)(functions guestAst)=true /\excludes_site ancestor_one_site clear_family clear_output=true /\
ancestor_one_site output_init=false /\ancestor_one_site(Seq clear_output output_tail)=false /\ancestor_one_site history_ancestor_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem history_ancestor_preserves_block input ctxt s0 k s t lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start history_ancestor_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->
evaluate(history_ancestor_call,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros D start M B Prior Saved At Time Bo Small Run.
destruct(observed_block_allocation ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path);rewrite Bo in G;injection G as <-.
destruct(initialized_state_record_before_output input ctxt s0 k initial bo D M Located Alloc)as(bs & Older & Keep).
destruct(block_record_at_observer ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(ancestor_return_frame en z bs (n2w 1) (bo+n2w off)%w v (Keep _ _ Path) eq_refl
ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia) Exec)) end.
Qed.
End Qz220c.

Module Qz220d.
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
Import Qz2f4 Qz431 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4bf Qz4b Qz2f9 Qz8c.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz99b Qz192 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz16a0 Qz954 Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qzcb0 Qz6ca Qz17fd Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f.
Import Qz1dd6 Qz1dd7 Qzd0f Qz972 Qz654 Qz19b Qz162.
Import Qz1dd9 Qz19e Qz973 Qz1dd8.
Import Qz1dda Qzbe8.
Import Qz1ddb.

Import Qz21f6 Qz21f7 Qzddd.
Import Qz684 Qz50 Qz21f9.
Import Qz21fa.

Import Qz195 Qz1dd5 Qz4be Qz516.
Import Qz21f8 Qze6d Qz752 Qz1b.
Import Qz2ff Qz17 Qz63 Qz4da Qz1dd4 Qz1820 Qz191 Qz17dc Qz21f5 Qz659 Qz9de Qz2f5 Qzfd7 Qz1a3 Qz46 Qz1890 Qz751 Qz750 Qz1a2.
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Import Base.
Import Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Import Qz19d.
Import Qz659.
Import Qz65a Qz2f4.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import Qz50.
Import finite_map alist.
Import Qz5 Qz3 Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2.
Import Qz34f Qz469.
Import Qz46a Qz46b Qz2c9 Qz195.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qza6 Qz4bb Qz7f Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Import Qzae8 Qz9c3 Qz9c4 Qz67a Qz680 Qz5c5 Qz655 Qz525 Qz183 Qz681 Qz73d Qz6b0 Qz5c7 Qz186 Qz46 Qz5c4 Qz69e.
Import Qzaeb.
Import Qz191 Qz248 Qz7e Qz51.
Import Qz659 Qz9de Qz2f5 Qz1 Qz19d.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1d Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz16cd Qzbe8 Qz31c Qz60f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qzdb Qz3a1 Qz2ff Qz162 Qz46 Qzbe7.
Import Qz2205 Qz21f8 Qz21fa Qz2206 Qz2207 Qz1ddb Qz1dd4 Qz1890 Qz684 Qze6d Qz2c8 Qz21f5 Qz2208.
Import Qz751.
Import Qz2209 Qz220a Qz21fc Qz1874 Qz1818 Qz5dd Qz5d6 Qz97e Qz5eb Qz22 Qz437 Qzd2f Qz436 Qz31a Qz316.

Import Qzbe9 Qz1565 Qz996 Qzfdc Qz62f Qz220b Qz1dd5 Qz4da Qz511 Qz4be Qz7e Qzfd7 Qz5da Qz2f5 Qz1877 Qz1820 Qz17dc Qz191 Qz750 Qzddd Qz5f Qz441 Qz43c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.










Definition allocation_route:=spine_route array_mark tx_body.



(* reach-only: a heap cell of the admission band (above the state_init buffers, below the block output
   record) and below the transaction descriptor array, keeps its word from the entry to the
   address-array allocation. The htab_set field frames and the descriptor-record geometry stay premises. *)
End Qz220d.

Module Qz220e.
Import Qz50.
Import Qz248.
Import Qz191.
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
Import Parameters SourceSemantics.
Import Qz516 Qz19a6 Qz220c Qz1876 Qz511 Qz2f5 Qzc7f Qz10dc Qz1c7 Qz4be Qz1d Qz17 Qz5 Qz3 Qz7e Qz31c Qz60f Qz2ff Qzfd7 Qz1a3 Qz51 Qz19b.
Import alignment.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz630 Qzfea Qz1a3 Qz2f5.
Import Qz10b9 Qzd59 Qz10ba.
Import Qz3a8 Qz399 Qz684 Qz62f Qz5f Qz5da Qz29d Qz46.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz630 Qzfea Qz1a3 Qz2f5.
Import Qzd59 Qz10ba.
Import Qz3a8 Qz399 Qz684 Qz62f Qz5f Qz5da Qz29d Qz46.
Import Qzd02 Qz10bb Qz10b9 Qzd20.
Import SourceSemantics.
Import Qz1876 Qz220c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem block_fresh_preserves_older {F}(start s t:state 64 F) lower bo x:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start block_fresh_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->
evaluate(block_fresh_call,s)=(None,t) ->memory t x=memory s x.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(block_record_at_observer block_fresh_site block_fresh_call start s lower fresh_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:guest_arenas s).
{ eapply(paired_source_arena block_fresh_site start s block_fresh_call lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v x Ms Exec hp fp sp Ptr Ord ltac:(lia))as(next & P & O & Grow & Keep);exact Keep end.
Qed.

Theorem history_ancestor_preserves_older input ctxt s0 k s t lower x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start history_ancestor_call s ->lower<=clock s ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
evaluate(history_ancestor_call,s)=(None,t) ->memory t x=memory s x.
Proof.
intros D start M B Prior Saved At Time Small Run.
destruct(observed_block_allocation ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path).
destruct(initialized_state_record_before_output input ctxt s0 k initial b D M Located Alloc)as(bs & Older & Keep).
pose proof(Small bs (Keep _ _ Path))as Bx.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(ancestor_return_frame en z bs (n2w 1) x v (Keep _ _ Path) eq_refl Bx Exec)) end.
Qed.

(* reach-only: from the first system call to the transaction loop, a cell below the block output
   record and above the block-state record keeps its word, given the system-call frame *)
Theorem systems_loop_word input ctxt s0 k initial lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->
exists b,reached Qz1d.entry_call start first_system_site b /\
follows_route systems_to_loop first_system_site b (Seq tx_loop tx_loop_tail)initial /\
forall x bo,(forall p u v,early_system p=true ->reached first_system_site b p u ->reached Qz1d.entry_call start p u ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v x=memory u x) ->
(forall s bs,reached first_system_site b history_ancestor_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->memory initial x=memory b x.
Proof.
intros D start M B U P Site Time.
destruct(systems_before_loop start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route (proj1 system_effects_checked) C Path)as Way.
exists b;split;[exact At|split;[exact Path|]].
intros x bo Sys Anc Bo Small.
assert(Same:forall (s t:state 64 HostMemory.HostMemory),memory_globals s=memory_globals t ->memory s x=memory b x ->memory t x=memory b x).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(loop_prefix_effects _ b initial _ _ _ (fun s=>memory s x=memory b x) Same _ Way (proj2 system_effects_checked) C (reached_root _ _))eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(classify_loop_effect p Mark)as[->|[->|Early]].
- eapply block_fresh_preserves_older;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
- exact(history_ancestor_preserves_older input ctxt s0 k s t lower x D M B U P Visit ltac:(lia) (fun bs H=>Anc s bs R H) Step).
- exact(Sys p s t Early R Visit Step ltac:(lia)).
Qed.
End Qz220e.

Module Qz220f.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz248 Qz4da.
Import Qz750 Qz74a Qz46 Qz1855 Qz3c Qz1dd4 Qz17dc Qzd87 Qz2f9 Qz159.
Example address_allocation_after_record:
forallb(cut_entry alloc_output_mark (binding_name "al_addrs") before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark (binding_name "al_addrs") before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark (binding_name "al_addrs") before_block_output address_array_allocation=false /\
forallb(excluded_entry (binding_name "al_addrs") Qz5da.writer_family)(functions guestAst)=true /\
excludes_site (binding_name "al_addrs") Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry (binding_name "al_addrs") clear_family)(functions guestAst)=true /\excludes_site (binding_name "al_addrs") clear_family clear_output=true /\
(binding_name "al_addrs") output_init=false /\(binding_name "al_addrs")(Seq clear_output output_tail)=false /\(binding_name "al_addrs") address_array_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz220f.

Module Qz2210.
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
Import Qz2f4 Qz431 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4bf Qz4b Qz2f9 Qz8c.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz99b Qz192 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz16a0 Qz954 Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qzcb0 Qz6ca Qz17fd Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f.
Import Qz1dd6 Qz1dd7 Qzd0f Qz972 Qz654 Qz19b Qz162.
Import Qz1dd9 Qz19e Qz973 Qz1dd8.
Import Qz1dda Qzbe8.
Import Qz1ddb.

Import Qz21f6 Qz21f7 Qzddd.
Import Qz684 Qz50 Qz21f9.
Import Qz21fa.

Import Qz195 Qz1dd5 Qz4be Qz516.
Import Qz21f8 Qze6d Qz752 Qz1b.
Import Qz2ff Qz17 Qz63 Qz4da Qz1dd4 Qz1820 Qz191 Qz17dc Qz21f5 Qz659 Qz9de Qz2f5 Qzfd7 Qz1a3 Qz46 Qz1890 Qz751 Qz750 Qz1a2.
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Import Base.
Import Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Import Qz19d.
Import Qz659.
Import Qz65a Qz2f4.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import Qz50.
Import finite_map alist.
Import Qz5 Qz3 Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2.
Import Qz34f Qz469.
Import Qz46a Qz46b Qz2c9 Qz195.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qza6 Qz4bb Qz7f Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Import Qzae8 Qz9c3 Qz9c4 Qz67a Qz680 Qz5c5 Qz655 Qz525 Qz183 Qz681 Qz73d Qz6b0 Qz5c7 Qz186 Qz46 Qz5c4 Qz69e.
Import Qzaeb.
Import Qz191 Qz248 Qz7e Qz51.
Import Qz659 Qz9de Qz2f5 Qz1 Qz19d.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1d Qz1a3 Qz1 Qz1a2 Qz1012 Qzb38 Qz16cd Qzbe8 Qz31c Qz60f Qzc8d Qz2200 Qz2204 Qz3d Qz17 Qz5 Qz3 Qzdb Qz3a1 Qz2ff Qz162 Qz46 Qzbe7.
Import Qz2205 Qz21f8 Qz21fa Qz2206 Qz2207 Qz1ddb Qz1dd4 Qz1890 Qz684 Qze6d Qz2c8 Qz21f5 Qz2208.
Import Qz751.
Import Qz2209 Qz220a Qz21fc Qz1874 Qz1818 Qz5dd Qz5d6 Qz97e Qz5eb Qz22 Qz437 Qzd2f Qz436 Qz31a Qz316.

Import Qzbe9 Qz1565 Qz996 Qzfdc Qz62f Qz220b Qz1dd5 Qz4da Qz511 Qz4be Qz7e Qzfd7 Qz5da Qz2f5 Qz1877 Qz1820 Qz17dc Qz191 Qz750 Qzddd Qz5f Qz441 Qz43c.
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
Import Qz19aa Qz10b9 Qz10bb.
Import SourceSemantics.

Import Qz1.

Import Qzc7f Qzc79 Qz31c.
Import Qz1c8 Qzc7a Qzc7c Qz4be Qz46c Qz3a6.
Import Qz10f4.
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a2 Qz1d.
Import Qz19aa Qz10b9 Qz10bb.
Import Qzf Qz99a Qz2f5 Qz6e2 Qzd21 Qz451 Qz1a3 Qz9ff Qzcef Qzced.
Import Qz19ab.
Import Qz50.
Import Qz248.
Import Qz191.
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
Import Parameters SourceSemantics.
Import Qz516 Qz19a6 Qz220c Qz1876 Qz511 Qz2f5 Qzc7f Qz10dc Qz1c7 Qz4be Qz1d Qz17 Qz5 Qz3 Qz7e Qz31c Qz60f Qz2ff Qzfd7 Qz1a3 Qz51 Qz19b.
Import alignment.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz630 Qzfea Qz1a3 Qz2f5.
Import Qz10b9 Qzd59 Qz10ba.
Import Qz3a8 Qz399 Qz684 Qz62f Qz5f Qz5da Qz29d Qz46.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz19d Qz7e Qz50 Qzc2c Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz630 Qzfea Qz1a3 Qz2f5.
Import Qzd59 Qz10ba.
Import Qz3a8 Qz399 Qz684 Qz62f Qz5f Qz5da Qz29d Qz46.
Import Qzd02 Qz10bb Qz10b9 Qzd20.
Import SourceSemantics.
Import Qz1876 Qz220c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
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
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Import Qz162 Qzc7e Qz1c7 Qz2ff Qzc7d Qz4d Qz1 Qz7f Qzdb Qz195.

Import Qz10d9 Qzc81 Qz29a Qza6 Qz8c Qz4bf Qz2a5 Qz4c Qz4be Qz5f Qz29d Qzc82.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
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
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Import Qz162 Qz29d Qzc7e Qz1c7 Qzc81 Qz2ff Qz4be Qz4bf Qzc7d Qz4c Qz4d Qz1 Qz7f Qz2a5 Qzdb Qz195 Qza6.
Import Qzc82.
Import Qz10dc Qz10db Qz10de Qzcd1 Qz39b Qz40a Qz70 Qz511 Qz248 Qz2f5 Qzfd7 Qz159 Qz1b Qz46 Qz4da.
Import Qz10d9 Qz516.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Import extra.
Import Qz31f Qz320 Qz2f4 Qz1c7 Qzc7b Qz34f Qz195.
Import Qz2a0 Qzc82 Qz4be Qzc7e.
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
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qz29d Qz384 Qz29f.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Import Qz10bf Qzc7e Qzc7d Qz194 Qz4c Qzdb Qz7f Qz3e Qz2f5 Qz159.
Import Qz10c0 Qzcd1 Qz40a Qz1a3 Qz2a0 Qz70 Qz46 Qz4d.
Import Qz10db Qz4d1 Qz51 Qz8c Qz3c Qz172.
Import Qz10df Qzc84 Qzc85 Qz39b Qz10dc Qz62f.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz8c Qz2ff.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz99b Qz192 Qz1a2 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz248 Qz4da.
Import Qz750 Qz74a Qz46 Qz1855 Qz3c Qz1dd4 Qz17dc Qzd87 Qz2f9 Qz159.
Import Qz220d Qz19ac Qz220e Qz21ed Qz220f Qzbe9 Qz19a6 Qzc84 Qzfdc Qz2f5 Qzfd7 Qzd2f Qz40a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the same proposition as AllocationBeneficiaryKey.beneficiary_execution_frame_at on the lead branch *)



(* remaining obligations, each for the block environment word be+32 *)
Definition system_environment_word {F}(start:state 64 F) lower:=forall p u v be,early_system p=true ->
reached Qz1d.entry_call start p u ->FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w.
End Qz2210.

Module Qz2211.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qz19d Qz51 Qz516 Qz93e Qz2f4 Qz100e Qz865 Qz5ea Qz5eb.
Import Qzc86 Qzc83 Qzccf Qz1061 Qz1065 Qz1063 Qz1064 Qzd43 Qz1068 Qz1049 Qz1048 Qz1067 Qz21ef Qz21f0 Qza01 Qz21f3 Qz21ee Qz431 Qz9e4 Qz3e Qz31f Qza00 Qz1a3 Qz754 Qz22 Qz437 Qz436 Qz1066 Qzc6c.
Import Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc81 Qza6 Qz29a Qz131 Qz70 Qz2c8 Qz248 Qz511 Qz4d Qz1b.
Import Qz60f.
Import Qz21f4 Qz2210 Qz753 Qzd2f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition heads:=match environment_prefix with Seq a (Seq b (Seq c (Seq d (Seq e _))))=>[a;b;c;d;e] |_=>[] end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0) end.
Local Example prefix_shape:environment_prefix=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq write_beneficiary beneficiary_prefix)))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

(* the block environment allocation: be is the old heap pointer and the heap moves past its 120 bytes *)
Theorem environment_heap_word {F}(s t:state 64 F) hp fp sp:mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\heap_ptr_at t(heap_next hp(n2w 120)) /\w2n hp+120<=w2n(heap_next hp(n2w 120)).
Proof.
intros M P O Run.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b hp fp sp M P O Alloc) as(B & Pb & _ & Fit & _).
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 120)));lia).
pose proof(mapped_preserved _ _ _ _ Clear Mb)as Mc.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(lia) Body) as(G & _).
assert(Gc:globals(set_locals(locals b)mid)=globals b)by exact G.
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(rewrite Gc;exact B).
rewrite prefix_shape in Writes.
destruct(environment_store_step _ _ 0 _ _ hp ltac:(lia) Mc Bc Room Writes)as(d1 & W1 & M1 & L1 & G1 & _).
destruct(environment_store_step _ _ 8 _ _ hp ltac:(lia) M1 ltac:(rewrite G1;exact Bc) Room W1)as(d2 & W2 & M2 & L2 & G2 & _).
destruct(environment_store_step _ _ 16 _ _ hp ltac:(lia) M2 ltac:(rewrite G2,G1;exact Bc) Room W2)as(d3 & W3 & M3 & L3 & G3 & _).
destruct(environment_store_step _ _ 24 _ _ hp ltac:(lia) M3 ltac:(rewrite G3,G2,G1;exact Bc) Room W3)as(d4 & W4 & M4 & L4 & G4 & _).
destruct(seq_done _ _ _ _ W4)as(u & Put & Tail).
pose proof(proj2(store_keeps_bindings _ _ _ _ Put))as Gu.
assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord hp))by(rewrite Gu,G4,G3,G2,G1;exact Bc).
destruct(beneficiary_prefix_safe F u t hp(mapped_preserved _ _ _ _ Put M4) Bu Room Tail)as(Gt & _).
assert(All:globals t=globals b)by(rewrite Gt,Gu,G4,G3,G2,G1;exact Gc).
split;[rewrite All;exact B|split;[unfold heap_ptr_at;rewrite All;exact(proj1 Pb)|exact Fit]].
Qed.

(* execute_environment_heap from the actual environment allocation, under the lower cut *)
End Qz2211.

Module Qz2212.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qz19d Qz51 Qz516 Qz93e Qz2f4 Qz100e Qz865 Qz5ea Qz5eb.
Import Qzc86 Qzc83 Qzccf Qz1061 Qz1065 Qz1063 Qz1064 Qzd43 Qz1068 Qz1049 Qz1048 Qz1067 Qz21ef Qz21f0 Qza01 Qz21f3 Qz21ee Qz431 Qz9e4 Qz3e Qz31f Qza00 Qz1a3 Qz754 Qz22 Qz437 Qz436 Qz1066 Qzc6c.
Import Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b Qz4be.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc81 Qza6 Qz29a Qz131 Qz70 Qz2c8 Qz248 Qz511 Qz4d Qz1b.
Import Qz60f.
Import Qz21f4 Qz2210 Qz753 Qzd2f.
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
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz9e3 Qz630 Qz3a5 Qz634 Qz5d9 Qz5db Qz19d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qz9ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29d Qz3 Qz2f5 Qz46b Qz99a Qzd57 Qz99b Qz17 Qz19d Qz7e Qz9b3 Qz40a Qz5f2 Qzd58 Qz46c Qz1a3 Qz5 Qz1d Qzd56 Qz6b7 Qz634 Qz9b4 Qz162 Qz1a2 Qz8c Qz4b.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz2ff Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc6c Qzc6a Qza22 Qzc6d Qz99b Qz99a Qz99c Qz1a3 Qz7e Qz19d Qz31f Qz2f4 Qz46b Qz1d Qz9e4 Qz3e Qz52 Qz51 Qz3 Qz5 Qz1 Qz29f Qz431 Qz30c Qzdb Qz194 Qz9e5.
Import Qz4be Qzd40.
Import SourceSemantics.
Import Qzc69 Qz9e6 Qz9ed Qz436 Qz162 Qz4b Qzb8f Qzb52 Qzb90 Qzc6b Qz22 Qzbd0.
Import Qz2211 Qzaea Qzced Qzd59 Qz9cc Qzd57 Qzd40 Qz2c8 Qz51 Qz511 Qz2f5 Qz5ea Qz6b7 Qz9e3 Qz890 Qz99a Qz5dc Qz5da Qz891.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* the block state record and the journal lie below the heap after state_init *)
Theorem initialized_tail_state_record input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->
exists bs stop,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at st stop /\w2n bs+80<=w2n stop.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0)by exact(returned_discard_has_clock _ _ _ _ Returned).
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_record_tables _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(base & stop & B & _ & H & _ & Lo & _).
exists base,stop;split;[exact B|split;[exact H|exact(proj1 Lo)]].
Qed.

Example header_observer_checked:
List.forallb(excluded_entry header_bind_mark before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry header_bind_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma before_header_site {F} a b(s u:state 64 F):code s=guest_table ->
header_bind_mark(Seq a b)=false ->excludes_site header_bind_mark before_database_calls a=true ->
reached(Seq a b)s header_binding u ->exists t,evaluate(a,s)=(None,t) /\reached b t header_binding u.
Proof.
intros C Off Clean Path;assert(Mark:header_bind_mark header_binding=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 header_observer_checked) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.

(* as WrapperNibbleWorkspace.wrapper_nibble_workspace, at the payload header binding *)
Theorem header_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start header_binding u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached header_binding u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry header_binding u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_header_site first_initializer _ entry u (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_header_site sha_start _ a u (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_header_site sponge_start _ b u (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_header_site mpt_ssz_start _ c u (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_header_site mpt_start _ d u (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
assert(Within:keeps_key nibble_key after_mpt_calls header_binding=true)by(vm_compute;reflexivity).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ header_bind_mark (proj2 header_observer_checked) Marks Writes Floor header_binding u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) Within Visit)).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.

Example location_keys_checked:
forallb(Qz2f5.entry_ok sk_key after_init_name)(functions guestAst)=true /\
forallb(Qz2f5.entry_ok(strlit "journal")after_init_name)(functions guestAst)=true /\
forallb(Qz2f5.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\
forallb(Qz2f5.entry_ok nibble_key after_mpt_calls)(functions guestAst)=true /\
forallb(Qz2f5.entry_ok workspace_key post_workspace_function)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

(* the block environment word lies above every startup and state_init buffer *)
Definition environment_located {F}(before:state 64 F)(a:word 64):=
w2n sponge_frontier<=w2n a /\
(forall ws,FLOOKUP(globals before)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall buf,FLOOKUP(globals before)nibble_key=Some(ValWord buf) ->w2n buf+64<=w2n a) /\
(forall key,FLOOKUP(globals before)sk_key=Some(ValWord key) ->w2n key+64<=w2n a) /\
(forall log,FLOOKUP(globals before)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n a) /\
(forall bs,FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n a).

Theorem environment_locations_cut input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
forall before,reached Qz1d.entry_call start exec_call before ->lower<=clock before ->
exists be hp,FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\heap_ptr_at before hp /\w2n(be+n2w 32)%w+8<=w2n hp /\
digit_workspace_before start(be+n2w 32)%w /\environment_located before(be+n2w 32)%w.
Proof.
intros D start Prior Saved before A Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h2 & bindings & rt & To2 & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h2 D To2)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(header_input_before_payload input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront & Gap & SiDigit & Keys).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act Ar)as(_ & Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:has_word e(strlit "si")si) end.
{ unfold has_word;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(header_beneficiary_return input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(path_clock_bound _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))
as(-> & st & raw & Rst & Raw & Hst & W & Fl).
destruct(raw_header_source start st (proj1 M) Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 (proj1 M) En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 (proj1 M) To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:allocated_through(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(execution_constructor_to_validation_cut start resumed before (hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before (hdr+n2w 40)%w (w2n(hdr+n2w 24)%w) D Root Next Arenas Floor
(ex_intro _ ws (conj Wv WsLow)))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves_cut start env before (hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab & _).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w (N.le_refl _) ltac:(lia) ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia) ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(environment_arenas start env lower M Base Prior Saved E ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia))as(hp & fp & sp & P & O).
destruct Ae as(ptr & Pp & Lo & _);rewrite(proj1 P)in Pp;injection Pp as <-.
destruct(environment_route _ env before (proj1 Me) Rest)as(t & Path & Tail).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Me) _ _ At) Tail)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Me) Path))as(last & Run & Mg).
destruct(environment_heap_word env last hp fp sp Me P O Run)as(Be & Ht & Grow).
unfold heap_ptr_at in Ht;rewrite(f_equal snd Mg:globals last=globals before)in Be,Ht.
assert(HpLim:w2n hp<=scratchStart)by exact(proj1(proj2 O)).
assert(Off:w2n(hp+n2w 32)%w=w2n hp+32)by(apply frame_slot_offset;change scratchStart with 2952790016 in HpLim;change(dimword 64)with 18446744073709551616;lia).
(* state_init buffers, read at the header binding *)
pose proof(path_code _ _ (proj1 M) _ _ To2)as C2.
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) (proj1 M) To2)as(sti & Reach & Route).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cst.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ sti h2 (proj1 header_scan_checked) (proj1(proj2 header_scan_checked)) Cst Route))as(mid & RunB & MgB).
pose proof(read_only_sound _ (@no_reads_sound _) _ (proj2(proj2 header_scan_checked)) _ _ _ Cst RunB)as MgS.
assert(Gh:globals h2=globals sti)by(change(snd(memory_globals h2)=snd(memory_globals sti));rewrite <-MgB,MgS;reflexivity).
destruct(initialized_tail_journal start sti M Base Reach)as(buf & log & stop & (Sk & J & _ & Ps) & Gbl & Glog & _).
destruct(initialized_tail_state_record input ctxt s0 k sti D Reach)as(bs & stop' & Bs & Ps' & Gbs).
unfold heap_ptr_at in Ptr,Ps';rewrite Gh in Ptr;rewrite Ptr in Ps,Ps';injection Ps as <-;injection Ps' as <-.
destruct(header_nibble_workspace start h2 hdr M Base To2 ltac:(unfold heap_ptr_at;rewrite Gh;exact Ptr))as(nib & Gnib & Nk).
pose proof(Nk _ _ (reached_root _ _))as N2.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
(* carried from the header binding to the execute_block call *)
assert(Carry:forall key allowed val,forallb(Qz2f5.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed payload_header_body=true ->keeps_key key allowed Qza00.constructor_tail=true ->
FLOOKUP(globals h2)key=Some val ->FLOOKUP(globals before)key=Some val).
{ intros key allowed val Cl K1 K2 V.
rewrite(proj2(reached_keeps_key _ _ Cl _ _ _ _ (path_code _ _ (proj1 M) _ _ Resume) K2 To)).
change(FLOOKUP(globals fin)key=Some val).
rewrite(run_keeps_key _ _ Cl (payload_header_body,_) (path_code _ _ (proj1 M) _ _ En) K1 _ _ Whole);exact V. }
assert(SkB:FLOOKUP(globals before)sk_key=Some(ValWord buf))by(apply(Carry _ _ _ CSk);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Sk]).
assert(JB:FLOOKUP(globals before)(strlit "journal")=Some(ValWord log))by(apply(Carry _ _ _ CJ);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact J]).
assert(BsB:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(apply(Carry _ _ _ CBs);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Bs]).
assert(NB:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(apply(Carry _ _ _ CNib);[vm_compute;reflexivity|vm_compute;reflexivity|exact N2]).
assert(WB:FLOOKUP(globals before)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ CWs _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function validation_site=true) Next));exact Wv. }
(* Limit arithmetic to allocation bounds. In particular, keep the
    reconstructed states out of the arithmetic context. *)
clear - Be Ht Off Grow SiDigit SiFront Gap Low Room WsLow Slot Top Lo Gnib Gbl Glog Gbs WB NB SkB JB BsB.
exists hp,(heap_next hp(n2w 120));split;[exact Be|split;[exact Ht|split;[rewrite Off;lia|split]]].
{ intros w Hw;pose proof(SiDigit w Hw);rewrite Off;lia. }
unfold environment_located;rewrite !Off;split;[lia|split;[intros w Hw;rewrite WB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite NB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite SkB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite JB in Hw;injection Hw as <-;lia|intros w Hw;rewrite BsB in Hw;injection Hw as <-;lia]]]]].
Qed.
End Qz2212.

Module Qz2213.
Import Qz31c Qz2ff Qz21ed Qz2212 Qz14f7.
Import Qz22 Qz437.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd68 Qzd62 Qz60f Qz29d Qz4b9 Qz2a3 Qz1 Qz1a3 Qz50 Qz5 Qz3 Qz19d Qz7e Qz17 Qz1d.
Import Qz2f5 Qz9ec Qzced Qz99a Qz6b7 Qzcdb Qz2a0 Qz1f54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma beacon_env_band args sys input ctxt s0 k b lower bo arr pl rows n bs cell be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
system_call_entry args b sys ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
w2n(block_key_address bs)+64<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
destruct(block_entry_word start b lower M (declaration_base _ _ _ D) U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env & hpE & Be & Hp & Room & _ & Loc).
rewrite BeB,Be in Name;injection Name as <-.
intros (vs & fn & ls & rt & _ & _ & Es) Root.
destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
destruct location_keys_checked as(CSk & _).
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
exact(proj1(proj2(proj2(proj2 Loc)))_ Sk).
Qed.
End Qz2213.

Module Qz2214.
Import Qz9ec.
Import Qz19a2.
Import Qz67b.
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
Import Qz1ef3 Qz1d6e Qz1f34 Qzdb Qz3 Qz2f5 Qz160b Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz191e Qz1a85 Qz1bf Qz46 Qze5 Qz1703 Qz1ba9 Qzd57 Qz160d Qz17 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz19d Qz996 Qz7e Qz51 Qz1a3 Qz160c Qz5 Qz1d Qz6b0 Qz1175 Qz175e.
Import Qz1f11 Qz1f10.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Definition tstore_saved_words (start s t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log builder fence first:Prop:=
exists kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) /\
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\
(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory s a).

Theorem tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
(forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first /\(forall a,contained_word tx 72 a \/contained_word fence (w2n first-w2n fence) a ->memory t a=memory s a) /\startup_stack t ev rec.
Proof.
intros D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run.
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
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s y /\forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory y a=memory s a).
assert(KeepTx:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords (Pair & Old);split.
- refine(beacon_pair_then s x y bs pl rows n bo arr tx log builder msg fence first Pair _).
destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
+ exact(beacon_pair_frame x y bs pl rows n bo arr tx log builder msg fence first Eq).
+ exact(beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After Dm Byte Keys Idx LowWords).
- intros i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Offset as(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell.
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & (Pt & Same) & StackT).
split;[exact Rt|split;[exact Pt|]].
split;[exists kb;exact(conj Init(conj (proj1 Order)(conj KeyGap Same)))|split;[|exact StackT]].
intros a W;apply Same;exact(tstore_record_word bs pl rows n bo arr tx log builder fence first kb a ltac:(lia) Before KeyGap After TF W). }
refine(placed_rows_dispatch Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Lo ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Py & Fields & St).
split;[exact Ry|split;[|exact St]].
split;[exact(beacon_pair_then s h y bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame s h bs pl rows n bo arr tx log builder msg fence first Eq) Py)|].
intros i Offset;rewrite Fields by exact Offset;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s).
Qed.

Theorem tstore_dispatch_live input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->driver_stack_placed s ->transaction_fields_after_record s tx ->message_warm_order s msg ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first /\driver_stack_placed t /\transaction_fields_after_record t tx /\message_warm_order t msg.
Proof.
intros D start main M Base Sys Path Time U P After (ev & rec & Fr & Lim & Gap & Stack) Fields Warm
(prior & (rn & L & Facts) & Bound) Fetch Run.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot.
pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
destruct(tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo L
D M Base Sys Path Time U P After Fr Gap Lim Stack Floor
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Fetch Run)
as((next & (c & Post) & End) & Pair & Saved & Same & Final).
split.
2:{ split;[exact Pair|split;[exact Saved|]].
split;[exists ev,rec;exact(conj Fr(conj Lim(conj Gap Final)))|].
pose proof Post as(_ & _ & _ & _ & (hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & MF & FH & _) & _).
pose proof(w2n_lt hp).
split.
- apply(transaction_field_floor_frame s t tx Fields);intros spec In;apply Same;left.
pose proof(tx_row_offset_fit spec In);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- refine(message_warm_order_frame s t msg ltac:(lia) _ Warm).
intros a In;apply Same;right;unfold contained_word in *;lia. }
exists next;split;[exists c,L;exact Post|exact End].
Qed.
End Qz2214.

Module Qz2215.
Import Ast.
Import SourceSemantics.
Import Qz1a49 Qz1a4a Qz1d Qz7e Qz3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Qz1a45 Qz2214 Qz1f34 Qz1a48 Qz1940 Qz1599 Qzd57 Qz9ec Qz46.
Open Scope N_scope.

Theorem tstore_driver_inputs input ctxt s0 k p (sys:state 64 HostMemory.HostMemory) head s t bs pl rows n bo arr tx log builder fence first cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p head ->
installed_key_before start pl ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
(forall a,driver_input_word head bs pl bo a ->memory s a=memory head a) ->
tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first ->
forall a,driver_input_word head bs pl bo a ->memory t a=memory head a.
Proof.
intros D start Sys At Low ((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab & _ & _ & J & _ & _ & _ & End & BA & _) & _)
Journal Earlier (kb & Init & Bs & Key & Saved).
rewrite Journal in J;injection J as <-.
specialize(Low kb Init).
pose proof(w2n_lt arr).
intros a E;rewrite <-(Earlier a E);apply Saved.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx a ltac:(lia) ltac:(lia) E)as(b & len & R & W).
assert(Away:w2n kb+32<=w2n a /\(w2n a+8<=w2n bs \/w2n bo<=w2n a)).
{ destruct E as[E|(_ & Below & _ & Work & _)].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- pose proof(proj2(proj1(system_workspace_order input ctxt s0 k sys p head a D Sys At)Work)kb Init);lia. }
split;[right;lia|split;[lia|split;[lia|]]].
exists b,len;split;[left;left;exact R|exact W].
Qed.
End Qz2215.

Module Qz2216.
Import panLang.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz205e Qz454 Qz1 Qz1972 Qz34d Qz44c Qz25f Qz1c1 Qz250 Qz1c5 Qz1c6 Qzf Qz17 Qz2c4 Qz2ff Qz3c Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* A live successor forces the child arm. Recover the exact call,
   retaining both the returned and caught exits. *)
Definition child_cleanup {F}(x y:state 64 F):Prop:=
exists mid fin ep en z,
reached frame_iteration x frame_finish_select mid /\state_frame mid=state_frame x /\
has_word mid(strlit "done")(n2w 1) /\evaluate(frame_finish_select,mid)=(None,fin) /\
~has_word fin(strlit "go")(n2w 0) /\y=leave_local x fin(strlit "done") /\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep kind_test=Some(ValWord(n2w 0)) /\
reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin) /\
state_frame en=state_frame ep /\reached child_arm ep Qz34d.finish_body en /\
((exists rv,evaluate(Qz34d.finish_body,en)=(Some(panSem.Return rv),z) /\state_frame fin=state_frame z) \/
(exists exn,evaluate(Qz34d.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame fin=state_frame u)).

Theorem continuing_cleanup {F}(x y:state 64 F) j:
mapped x ->evaluate(frame_iteration,x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step x y j ->
child_cleanup x y.
Proof.
intros M Run Next (mid & fin & work & Sel & Done & Same & End & _).
assert(At:reached frame_iteration x frame_finish_select mid).
{ change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Sel)]. }
assert(Eq:y=leave_local x fin(strlit "done")).
{ change(evaluate(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select),x)=(None,y))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite (evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,End in Run;rewrite (proj2 (bool_decide_spec _) eq_refl)in Run;now injection Run. }
assert(Go:~has_word fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Eq in Next;destruct(frame_loop_enter _ Next)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity. }
destruct(finish_branches_root mid fin Done End)as(ep & _ & Epi & [(Stop & _)|(Test & Arm & Eval)]);[contradiction|].
destruct(beacon_child_exit ep fin (path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Arm) Eval)as(en & z & Frame & Visit & Exit).
exists mid,fin,ep,en,z;do 12 (split;[assumption|]);exact Exit.
Qed.
End Qz2216.

Module Qz2217.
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
Import Qzdb Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz2da Qz352 Qz1bf Qz46 Qz2b2 Qze5 Qzd8a Qz45b Qz17 Qz90 Qz10 Qzef9 Qz7e Qz50 Qz1919 Qz5 Qz1cd2 Qz1cd3 Qzc Qzed0.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.


(* The exception handler only needs three globals, independently of
   stack placement or the location of the storage key. *)
Lemma simple2_word_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec watch:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
handler_outside ev rec watch ->
let Q:=fun y:state 64 F=>memory y watch=memory a watch /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
memory y watch=memory a watch) ->
evaluate(frame_dispatch_call,a)=(None,out) ->active_child out ev /\memory out watch=memory a watch.
Proof.
intros Live Site Fetch M Fe Gap Hand Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[now rewrite(f_equal (@memory 64 _) SF:memory y=memory x)|].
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
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(conj Ez Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ez|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Words watch Hand);exact Qz.
Qed.

Definition destruct_watch (ev x:word 64):=x=(ev+n2w 112)%w \/w2n ev+280<=w2n x.

Lemma destruct_word_dispatch {F} main(start s t:state 64 F)ev rec:
startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body guestFn_op_selfdestruct)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_selfdestruct,h)=(r,y) ->finish_or_error r ->
forall x,destruct_watch ev x ->memory y x=memory s x) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Body Run.
assert(Watch:forall x,destruct_watch ev x ->active_child t ev /\memory t x=memory s x).
2:{ destruct(Watch _ (or_introl eq_refl))as(A & W);exact(conj A(conj W(fun x H=>proj2(Watch x (or_intror H))))). }
intros x Where.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold destruct_watch in Where;destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
exact(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec x St Site Fetch M Fr Gap Hd
(fun h y r Hit Eq Eval Good=>Body h y r Hit Eq Eval Good x Where) Run).
Qed.
End Qz2217.

Module Qz2218.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qz21c8 Qz21e1 Qz21e2 Qzdb Qzd8a Qz1ebf Qzf43 Qz2c4 Qz1c6 Qz1c5 Qz2a3 Qzf.
Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition located_target (s:S) msg bs:Prop:=
forall ev,active_child s ev ->target_location s ev msg bs.

Lemma located_seed (head:S) msg bs dst:
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
located_target head msg bs.
Proof.
intros Slot To End.
intros ev A;refine(root_target_location head head ev msg bs dst To End _ A).
intros [(child & Act & Bad)|Bad];[exact(Bad(Slot child Act))|exact(Bad eq_refl)].
Qed.

(* A change of active frame is legal. Only follow the first step where
   locating the destination of the new active frame becomes impossible. *)
Definition target_loss (head:S) msg bs (Filter:S->S->Prop) cut (C G:S->Prop):Prop:=
exists x y ev,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
located_target (dec_clock x) msg bs /\active_child y ev /\~target_location y ev msg bs /\
Filter (dec_clock x) y /\
(~active_child x ev \/gas_cell y ev 112<>gas_cell x ev 112 \/
exists pm,gas_cell x ev 112=panSem.Word pm /\gas_cell y pm 32<>gas_cell x pm 32).
End Qz2218.

Module Qz2219.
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

Import Qz21e4 Qz2217 Qz21e8 Qz2218 Qz13e7 Qzdb Qz454 Qz2f5 Qz2df Qz2da Qz2d9 Qz46 Qz2b2 Qzd8a Qz17 Qz1911 Qzef9 Qz50 Qz51 Qz13e8 Qz5 Qze5f Qzed0 Qz162 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma catch_record_keep (s t:S) tx msg hp bs:
heap_ptr_at t hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
call_records s t tx msg /\ (located_target s msg bs ->located_target t msg bs).
Proof.
intros Hp Cap Msg Tx Ms Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
assert(H:heap_ptr_at s hp).
{ unfold heap_ptr_at in Hp;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Keys in Hp;[exact Hp|unfold catalog_opcode_keys,table_global_keys;cbn;tauto]. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Keep:call_records s (set_locals(locals s)u) tx msg).
{ refine(records_from_words s _ tx msg hp hp H Hp (N.le_refl _) D Byte _).
intros p Cell;apply Words;pose proof(record_word_bound s tx msg hp H Msg Tx p Cell);lia. }
split;[exact Keep|].
intros Loc e Active;unfold active_child in Active;change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord e))in Active.
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Ev in Active;injection Active as <-.
destruct(Loc ev A)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr.
destruct(exception_frame_keys en u ev rec err rv [] eq_refl Ms E A C Fr Gap eq_refl Body)as(_ & High).
assert(W:forall x,destruct_watch ev x ->memory u x=memory s x).
{ intros x Where.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold destruct_watch in Where;destruct Where as[->|Above];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro Eq;apply(f_equal w2n)in Eq;lia]).
exact(High x Hd). }
split;[unfold gas_cell;cbn[set_locals memory];rewrite W by(now left);exact Slot|].
split;[|exact(conj Key Place)].
destruct Place as[->|Top];[rewrite(proj1 Keep);exact Field|].
unfold gas_cell;cbn[set_locals memory];rewrite W by(now right);exact Field.
Qed.

Lemma record_suffix (z t:S) tx msg bs:
mapped z ->driver_stack_placed t ->
(exists hp,heap_ptr_at t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
call_records z t tx msg /\ (located_target z msg bs ->located_target t msg bs).
Proof.
intros M Stack (hp & Hp & Cap & Msg & Tx) Cases.
assert(F:forall a b:S,state_frame b=state_frame a ->located_target a msg bs ->located_target b msg bs).
{ intros a b Eq;change(located_target(state_frame a)msg bs ->located_target(state_frame b)msg bs);now rewrite Eq. }
destruct Cases as[Eq|(h & u & H & Catch & U)].
- exact(conj(call_records_frame z t tx msg Eq)(F z t Eq)).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at in *;now rewrite <-(f_equal globals U:globals t=globals u)).
assert(St:driver_stack_placed u).
{ destruct Stack as(ev & rec & Fr & Lo & Gap & St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(startup_stack_data t u ev rec);[|exact St].
change(memory_globals(state_frame u)=memory_globals(state_frame t));now rewrite U. }
destruct(catch_record_keep h u tx msg hp bs Hu Cap Msg Tx Mh St Catch)as(K & L).
split.
+ exact(call_records_trans z h t tx msg(call_records_frame z h tx msg H)
(call_records_trans h u t tx msg K(call_records_frame u t tx msg U))).
+ intro Loc;exact(F u t U(L(F z h H Loc))).
Qed.
End Qz2219.

Module Qz221a.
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
Import Qz21e8 Qz1f4f Qz46 Qze5 Qz1b09 Qz1adc Qzefa Qz1b90 Qzf0b Qz67b Qz6b0 Qz162 Qzd66 Qz889.
Open Scope N_scope.

Definition emit_layout {F}(s:state 64 F) ev tx msg:=
owned_merge_log s ev (fun p=>record_word s tx msg p \/p=(ev+n2w 88)%w).

Lemma reserved_record_word {F}(s:state 64 F)bs tx msg fence first owns data size:
runtime_tables_owning s bs tx msg fence first owns ->owns data size ->w2n msg+176<=w2n data ->
forall p,record_word s tx msg p ->w2n p+8<=w2n data \/w2n data+size<=w2n p.
Proof.
intros R O Above p Word.
destruct(reserved_lookup_apart s bs tx msg fence first owns data size R O Above)
as(hp & old & fresh & warm & Ptr & _ & Tx & _ & Ready & Apart).
destruct R as(h & _ & _ & _ & _ & _ & _ & _ & TF & FM & MF & FH & _).
apply Apart.
destruct Word as[->|(spec & Kind & [->|(top & r & base & len & _ & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s top hp r q (proj1 Tr) (Ready q I) Same)as Id;subst q.
right;right;right;exists r,base,len;auto.
Qed.

Lemma reserved_emit_layout {F}(s:state 64 F)ev rec bs tx msg fence first hp:
frame_record ev ->full_packet s ev rec ->reserved_log s bs tx msg fence first ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
emit_layout s ev tx msg.
Proof.
intros (Pf & Roof & _) (tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Fit & End & _) & _) Res H Hi Msg Tx.
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,List.In i [0;8;16] ->w2n(l+n2w i)%w=w2n l+i).
{ intros i In;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia. }
intros p [Watch| ->].
- pose proof(record_word_bound s tx msg hp H Msg Tx p Watch)as Bound.
intros[(i & In & ->)|Span];[rewrite Off in Bound by exact In;lia|].
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Res l data cap Slot (proj1 Vec)(proj2(proj2 Vec))Small ltac:(lia))as(Above & owns & Rt & O).
destruct(reserved_record_word s bs tx msg fence first owns data _ Rt O Above p Watch);lia.
- assert(Top:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros[(i & In & E)|Span];[apply(f_equal w2n)in E;rewrite Off in E by exact In;cbn in In;intuition lia|lia].
Qed.
End Qz221a.

Module Qz221b.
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
Import Qz221a Qz21e8 Qz1f42 Qzdb Qz16f4 Qz10a8 Qzefa Qz6b0 Qz162 Qz1173 Qze55 Qze1d.
Open Scope N_scope.

(* The footprint can be recovered from any pre-existing linked row:
   unchanged segments determine the instance uniquely at the later site. *)
Lemma record_word_back {F}(s t:state 64 F)tx msg hp:
remaining_links s tx ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->
forall p,record_word t tx msg p ->record_word s tx msg p.
Proof.
intros (St & Cr) H Dom Byte Keep p [A|(spec & Kind & [Slot|(h & r & base & len & _ & Field & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- assert(Link:linked_transaction_field s tx spec)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0 & q & H0 & Old & Live).
pose proof(heap_fold s hp h0 H H0)as Eq;subst h0.
assert(Same:gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ apply Keep;right;exists spec;auto. }
rewrite Same,Old in Field;injection Field as Addr.
assert(New:truncate_row t hp q).
{ apply(truncate_row_segments s t hp q Live Dom Byte).
intros b n a Sg C;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,q,b,n;auto 6. }
pose proof(reusable_address_unique t hp h q r (proj1 New)(proj1 Tr)Addr)as Id;subst r.
right;exists spec;split;[exact Kind|right];exists hp,q,base,len;auto 6.
Qed.

Definition log_header_frame {F}(s t:state 64 F) ev:Prop:=
gas_cell t ev 88=gas_cell s ev 88 /\
forall l,gas_cell s ev 88=Word l ->forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i.




Import Qz1b09 Qz46 Qze5.

(* A setter may replace the transaction's arrays. Fresh words lie in
   the heap space that was free at the start of the prefix. *)
Definition record_coverage {F}(s t:state 64 F) tx msg (hp:word 64):Prop:=
forall p,record_word t tx msg p ->
record_word s tx msg p \/ w2n hp<=w2n p<scratchStart.

Lemma emit_layout_coverage {F}(s t:state 64 F)ev tx msg hp rec:
frame_record ev ->full_packet s ev rec ->heap_ptr_at s hp ->
emit_layout s ev tx msg ->log_header_frame s t ev ->
record_coverage s t tx msg hp ->emit_layout t ev tx msg.
Proof.
intros (_ & Roof & _) (tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Safe) Ptr
(l & data & n & cap & Slot & (Data & Len & Size) & Low & Gap & Pos & Fit & End & Clear) (Pub & Header) Back.
exists l,data,n,cap;rewrite Pub;split;[exact Slot|split].
- unfold vector_words;rewrite !Header by(first[exact Slot|cbn;auto]);auto.
- refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p [W|R];[|apply Clear;auto].
destruct(Back p W)as[Old|Fresh];[apply Clear;auto|].
change scratchEnd with 2965299200 in Roof.
intros[(i & In & ->)|Span].
+ rewrite frame_slot_offset in Fresh.
* lia.
* change(dimword 64)with 18446744073709551616;cbn in In;intuition lia.
+ assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(proj2(Safe l data cap Slot Data Size Small) ltac:(lia) (cap-1) ltac:(lia))
as((h & H & Bound) & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as Eq;subst h;lia.
Qed.
End Qz221b.

Module Qz221c.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qze58 Qz3 Qz1 Qz46 Qz183 Qz17 Qzded Qzefd Qzdea Qzd6c Qz1705 Qz18ab Qz5 Qz67b Qz9fd Qz6b0 Qzf80 Qz162 Qz9f7 Qz1173 Qz889 Qze55 Qze1d Qz4b.

Open Scope N_scope.

Import Qz221b Qz21e8 Qz1f42 Qz16f4 Qze20 Qzefa Qz1eac.
Import Parameters.
Local Opaque evaluate guest_table.

Lemma coverage_trans {F}(s t u:state 64 F)tx msg hp top:
record_coverage s t tx msg hp ->record_coverage t u tx msg top ->
w2n hp<=w2n top ->record_coverage s u tx msg hp.
Proof.
intros A B Le p W;destruct(B p W)as[Mid|Fresh];[exact(A p Mid)|right;lia].
Qed.

Lemma transaction_set_coverage {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
remaining_links s tx ->record_coverage s t tx msg hp.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run (St & Cr).
destruct(returning_transaction_set_keeps_linked_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as((stop & old & fresh & warm & Stop & _ & Hi & _) & Cells & _).
intros p [A|(peer & Kind & [Addr|(h & q & b & len & H & Field & Tr & Seg & Cell)])].
- left;now left.
- left;right;exists peer;auto.
- assert(Fit:record_offset peer+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Cells in Field by exact Fit.
destruct(classic(peer=spec))as[->|Ne].
+ rewrite Slot in Field;injection Field as Eq.
destruct(public_set_supported_key s t hp r key (Word value) ret Linked Ptr Align Limit Key Map T K V Run)
as[Same|(ns & ord & top & Pt & _ & New)].
* pose proof(reusable_address_unique t hp h r q (proj1 Same)(proj1 Tr)Eq)as Id;subst q.
left;right;exists spec;split;[exact Kind|right];exists hp,r,b,len;auto 6.
* pose proof(reusable_address_unique t top h _ q (proj1 New)(proj1 Tr)Eq)as Id;subst q.
pose proof(heap_fold t stop top Stop Pt)as Id;subst top.
pose proof New as((Base & _ & Str & Rep) & _).
destruct(reusable_table_contents_segments t stop _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & ((Hdr & NR & OR) & KL & KN & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
{ left;right;exists spec;split;[exact Kind|right];exists hp,r,(table_address r),88.
refine(conj Ptr(conj Slot(conj Linked(conj (or_introl(conj eq_refl eq_refl)) Cell)))). }
all: right;unfold contained_word in Cell;change(w2n heap_limit)with scratchStart in Hi;
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR,Cell,End;lia.
+ assert(Link:linked_transaction_field s tx peer)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0 & other & Heap & Other & Row).
pose proof(heap_fold s hp h0 Ptr Heap)as Id;subst h0.
rewrite Other in Field;injection Field as Eq.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Ne) Slot (proj1 Linked) Other (proj1 Row))as Apart.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(New:truncate_row t hp other).
{ apply(truncate_row_segments s t hp other Row Domain Byte).
intros c n0 a Sg C.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c n0 Sg)as(Low & Len & Top).
exact(reusable_set_segment s t hp r key value ret (proj1 Linked)Ptr Limit Map T K V Run
c n0 a Low Len Top((proj1(apart_as_segments _ _))Apart c n0 Sg)C). }
pose proof(reusable_address_unique t hp h other q (proj1 New)(proj1 Tr)Eq)as Id;subst q.
left;right;exists peer;split;[exact Kind|right];exists hp,other,b,len;auto 6.
Qed.
End Qz221c.

Module Qz221d.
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
Import Qz21e4 Qz21e8 Qzdb Qz1a88 Qz16f4 Qz46 Qz50 Qzefa Qzdea Qzd6c Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze55 Qze1d.
Open Scope N_scope.

Definition record_frame {F}(s t:state 64 F)tx msg:Prop:=
forall p,record_word s tx msg p ->memory t p=memory s p /\record_word t tx msg p.

Lemma record_frame_trans {F}(s u t:state 64 F)tx msg:
record_frame s u tx msg ->record_frame u t tx msg ->record_frame s t tx msg.
Proof.
intros A B p W;destruct(A p W)as(E & V);destruct(B p V)as(Ft & Post);exact(conj(eq_trans Ft E)Post).
Qed.

Lemma record_frame_data {F}(s t:state 64 F)tx msg:
state_frame t=state_frame s ->record_frame s t tx msg.
Proof.
intros E p W;pose proof(f_equal (@memory 64 _)E:memory t=memory s)as Mem.
split;[now rewrite Mem|].
destruct W as[A|(spec & Kind & [Slot|(hp & r & base & len & H & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists hp,r,base,len.
refine(conj _ (conj _ (conj (truncate_row_data s t hp r Mem (f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)Tr)(conj Seg Cell)))).
+ change(heap_ptr_at(state_frame t)hp);rewrite E;exact H.
+ unfold gas_cell;rewrite Mem;exact Slot.
Qed.

Lemma record_frame_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->
gas_cell t msg 32=gas_cell s msg 32 ->
(forall spec,call_mark spec ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,heap_ptr_at s hp ->
gas_cell s tx(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
record_frame s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) Dom Byte Field Slots Keep.
intros p [->|(spec & Kind & [->|(h & r & b & len & H & Slot & Tr & Seg & Cell)])].
- split;[exact Field|now left].
- split;[exact(Slots spec Kind)|right;exists spec;auto].
- split;[exact(Keep spec Kind h r H Slot Tr b len p Seg Cell)|].
right;exists spec;split;[exact Kind|right].
pose proof(truncate_row_segments s t h r Tr Dom Byte (Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite (Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(reusable_address_unique t h top r q (proj1 Post) Ready Same)as Id;subst q.
exists top,r,b,len;rewrite Slots by assumption.
exact(conj Ptr(conj Slot(conj(conj Ready(proj2 Post))(conj Seg Cell)))).
Qed.

Lemma record_frame_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
record_frame s t tx msg.
Proof.
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _) R Ptr Dom Byte Keep.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
refine(record_frame_rows s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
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
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Qz221d.

Module Qz221e.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qz221b Qz221c Qz221d Qz1f42 Qzdb Qz3 Qz1 Qz16f4 Qz17 Qzded Qz51 Qzd6c Qz1705 Qz5 Qz9fd Qz6b0 Qzf80 Qz162 Qz9f7 Qz889 Qze1d Qz4b.
Open Scope N_scope.

Import Parameters.
Local Opaque evaluate guest_table.


Import finite_map.

Definition covered_step {F}(s t:state 64 F)tx msg:Prop:=
forall hp,heap_ptr_at s hp ->exists stop,heap_ptr_at t stop /\
w2n hp<=w2n stop /\record_coverage s t tx msg hp.

Lemma covered_trans {F}(s t u:state 64 F)tx msg:
covered_step s t tx msg ->covered_step t u tx msg ->covered_step s u tx msg.
Proof.
intros A B hp H;destruct(A hp H)as(top & Pt & Le & X).
destruct(B top Pt)as(stop & Ps & Le2 & Y).
exists stop;exact(conj Ps(conj (N.le_trans _ _ _ Le Le2)(coverage_trans s t u tx msg hp top X Y Le))).
Qed.

Lemma covered_data {F}(s t:state 64 F)tx msg:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->covered_step s t tx msg.
Proof.
intros Data Dom Byte hp H.
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(M:memory t=memory s)by exact(f_equal fst Data).
exists hp;split;[unfold heap_ptr_at;now rewrite G|split;[lia|]].
intros p W;left.
destruct W as[A|(spec & Kind & [Slot|(h & r & base & len & Ph & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists h,r,base,len.
refine(conj _ (conj _ (conj (truncate_row_data t s h r (eq_sym M)(eq_sym Dom)(eq_sym Byte)Tr)(conj Seg Cell)))).
+ unfold heap_ptr_at in Ph;now rewrite G in Ph.
+ unfold gas_cell in Slot;now rewrite M in Slot.
Qed.

Lemma covered_frame {F}(s t:state 64 F)tx msg hp stop:
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->remaining_links s tx ->
record_frame s t tx msg ->covered_step s t tx msg.
Proof.
intros H P Le Dom Byte L Fr h Ph.
pose proof(heap_fold s hp h H Ph)as Eq;subst h.
exists stop;refine(conj P(conj Le _)).
intros p W;left;exact(record_word_back s t tx msg hp L H Dom Byte (fun a U=>proj1(Fr a U)) p W).
Qed.

Lemma covered_set {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
remaining_links s tx ->covered_step s t tx msg.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links h Ph.
pose proof(heap_fold s hp h Ptr Ph)as Eq;subst h.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit (or_introl Key) Map T K V Run)
as(stop & target & Stop & Span & _).
exists stop;exact(conj Stop(conj (proj1 Span)
(transaction_set_coverage s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret
Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links))).
Qed.
End Qz221e.

Module Qz221f.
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
Import Qz993 Qzd6b Qz221d Qz6b5 Qzdb Qz3 Qz1 Qz994 Qz171d Qz46 Qz183 Qz11fa Qz17 Qz50 Qzefa Qzefd Qz1a52 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma record_frame_set {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/
exists spec,List.In spec tx_rows /\(record_offset spec<>24 /\record_offset spec<>56) /\
List.In item fresh /\leaf_table_slot s tx(record_offset spec)(table_address item)) ->
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "t")(table_address item) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
record_frame s t tx msg.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec & _ & _ & I & _)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_segment en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)(proj2(proj1 Group item In)) b len Ob) Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(record_frame_rows s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Exit,<-Entry;exact D.
- change(be(state_frame t)=be(state_frame s));rewrite Exit,<-Entry;exact B.
- unfold gas_cell;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
assert(Ne:table_address item<>table_address q).
{ destruct Where as[Old|[W|(sp & Sp & Off & It & Sl)]].
- rewrite map_app in ND;exact(nodup_app_distinct old fresh item q (proj1(nodup_app_inv _ _ ND)) Old Iq).
- intro E;apply(nodup_app_distinct (old++fresh) warm q item ND (in_or_app _ _ _ (or_intror Iq)) W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member _ Sl (proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Lemma record_frame_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset spec)name,s)=(None,t) ->
record_frame s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(record_frame_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj _ (conj _ Slot)));[lia|]. rewrite Eq;apply in_elt.
Qed.

Lemma record_frame_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
record_frame s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(record_frame_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End Qz221f.

Module Qz2220.
Import Base.
Import words.
Import panSem.
Import Qzd6b Qzdb Qze58 Qz46 Qz183 Qzefa Qzdea Qzd6c Qz1172 Qz67b Qz9fd Qz6b0 Qz162 Qz1173 Qz889 Qze55 Qze1d.

Import Qz221d Qz221f Qz21e4 Qz21e8 Qz16f4 Qz17 Qz1 Qz3 Qzd66 Qz50 Qz5.
Import extra.
Import string.
Import mlstring.
Import Ast.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma record_frame_owned {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp base bytes:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->message_table_regions bs pl rows n bo arr tx log builder fence first base bytes ->
w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->
memory t a=memory s a) ->record_frame s t tx msg.
Proof.
intros Tables Post Ptr Owned Before Domain Byte Keep.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & TxFence & Fence & Msg & First & _).
pose proof(heap_fold s hp cap Ptr Heap)as Eq;subst cap.
refine(record_frame_rows s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- unfold gas_cell;apply Keep;[|right];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;[|right];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind cap row H Slot Linked b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(heap_fold s hp cap Ptr H)as Eq;subst cap.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec (table_address row)Tables Member Slot)as(h & actual & Hp & _ & Address & _ & Actual & Apart).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Actual (proj1 Linked) Address)).
subst actual.
destruct(proj1 Linked)as(Low & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Low Wide b len Seg)as(_ & _ & Top).
specialize(Apart base bytes b len Owned Seg).
unfold segment_apart in Apart;unfold contained_word in Cell;apply Keep;lia.
Qed.

Lemma record_frame_peer {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->record_offset spec<>24 ->record_offset spec<>56 ->
gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
record_frame s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post Member A B Cell M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
pose proof(proj2 Slot)as Read;rewrite Cell in Read;injection Read as ->.
refine(record_frame_set s t s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret
Lay Post _ M eq_refl eq_refl T K V Run).
right;right;exists spec;refine(conj Member(conj (conj A B)(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
End Qz2220.

Module Qz2221.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz993 Qzd6b Qzdf9 Qz464 Qz2a0 Qz21c2 Qz3 Qz1bf9 Qz1 Qz159 Qz1d73 Qz17e Qzdf8 Qzcfe Qzd57 Qz1155 Qz17 Qz4d0 Qz63 Qz1aab Qz1aa7 Qz2ff Qz196 Qz51 Qze6e Qzcfd Qzd6c Qzf0b Qz5 Qz9ec Qz6b0 Qz162 Qz1a2 Qz889 Qz4b.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Lemma owning_data_same {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->memory_globals t=memory_globals s ->
memaddrs t=memaddrs s ->be t=be s ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros R Data D B.
pose proof R as(hp & _ & _ & _ & P & A & Max & _).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(owning_heap_frame s t bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold heap_ptr_at;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.

Theorem get_code_regions {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run owns Rt.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(owning_data_same s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(owning_data_same s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(owning_storage_key_frame entry z bs tx msg fence first O
(owning_state_frame en entry _ _ _ _ _ _ eq_refl Pre) BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(owning_linked_transaction_read_mark u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h (owning_state_frame z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia) Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(owning_data_same mid t _ _ _ _ _ _ Imid All D B).
Qed.
End Qz2221.

Module Qz2222.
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
Import Qz2221 Qz16f4 Qz1aab Qz50 Qz51 Qzf0b Qz67b Qzde9.
Open Scope N_scope.

(* Writers may add rows or replace arrays.  The part of the heap reserved
   for suspended frames above the message remains available and unchanged. *)
Definition relocation_step {F}(x y:state 64 F)bs tx msg fence first :=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning y bs tx msg fence first owns /\
forall b len,owns b len ->w2n msg+176<=w2n b ->
forall p,contained_word b len p ->memory y p=memory x p.

Lemma relocation_data {F}(x y:state 64 F)bs tx msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
relocation_step x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(owning_data_same x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma relocation_frame {F}(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->relocation_step x y bs tx msg fence first.
Proof.
intro E;exact(relocation_data x y bs tx msg fence first (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)).
Qed.

Lemma relocation_trans {F}(s x y:state 64 F)bs tx msg fence first:
relocation_step s x bs tx msg fence first ->relocation_step x y bs tx msg fence first ->
relocation_step s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx & X);destruct(B owns Rx)as(Ry & Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Lemma relocation_heap {F}(s t:state 64 F)bs tx msg fence first hp stop:
table_heap_frame s t hp stop ->relocation_step s t bs tx msg fence first.
Proof.
intros Frame owns R;split;[exact(owning_heap_frame s t bs tx msg fence first owns hp stop R Frame)|].
intros b len I L p W.
destruct Frame as[Ptr _ _ _ _ _ _ _ Keep].
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
destruct(Bound b len I)as(_ & _ & End);unfold contained_word in W;apply Keep;lia.
Qed.
End Qz2222.

Module Qz2223.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qzd6b Qzdf9 Qz464 Qz221e Qz2220 Qz1f42 Qzdb Qz3 Qz1eaa Qz1ead Qz17ad Qz1 Qz2f4 Qz17e Qz117a Qz17 Qzdfe Qz942 Qz944 Qz2ff Qz945 Qz1179 Qz19d Qz31f Qzeaf Qz7e Qz1eab Qz115a Qz51 Qzefa Qzd6c Qz1172 Qz5 Qz67b Qz9fd Qz9ec Qz6b7 Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qz1a2 Qz1173 Qz889 Qz18f4 Qze1d.
Import Qz2222 Qz1a59 Qz18bb Qz1d73 Qz1aa7 Qzded.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->remaining_links s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg /\relocation_step en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg /\relocation_step en s bs tx msg fence first).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cov & Rel);split.
- exact(covered_trans en s t tx msg Cov (covered_data s t tx msg Data Dom Byte)).
- exact(relocation_trans en s t bs tx msg fence first Rel (relocation_data s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(covered_data en en tx msg eq_refl eq_refl eq_refl)(relocation_frame en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(relocation_trans en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key (n2w 1) ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query (path_mapped _ _ _ _ Map Entered) T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0 (or_intror I) W). }
exact(covered_set z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key (n2w 1) ret
Tables MemberMark Field Selected Ptr Align Hi Query (path_mapped _ _ _ _ Map Entered) T K V Run (marked_links z tx Links)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(relocation_trans en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
pose proof(owning_storage_key_frame z t bs tx msg fence first O Group (or_introl Buffer)
(proj1 Order)(proj2 Order) Names Domain Byte Words)as Post.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I Bound p0 W;apply Words;right;pose proof(proj2 Order);unfold contained_word in W;lia. }
apply(covered_frame z t tx msg hp hp Ptr Stop (N.le_refl _) Domain Byte (marked_links z tx Links)).
exact(record_frame_owned z t bs pl rows n bo arr tx log builder msg fence first hp (block_key_address bs) 64
Tables Next Ptr Buffer (proj2 Order) Domain Byte Writes).
Qed.
End Qz2223.

Module Qz2224.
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
Import Qz21e4 Qz319 Qzdb Qz46 Qzdea Qz67b Qz6b0 Qz162 Qz1173 Qze55.
Open Scope N_scope.

(* The witness cache can relocate, so the stack suffix only relies on
   the current heap frontier and the two linked rows. *)
Lemma linked_low {F}(s t:state 64 F)tx msg:
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
heap_in_range s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
call_records s t tx msg.
Proof.
intros Tx Msg (hp & H & _ & Cap & _) D B G W.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split;[unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia|].
assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(q & r & Ptr & Slot & Row).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
exists hp,r;split;[unfold heap_ptr_at;now rewrite G|split].
- assert(Off:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;rewrite W;[exact Slot|rewrite frame_slot_offset by lia;lia].
- refine(truncate_row_segments s t hp r Row D B _).
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
apply W;unfold contained_word in Cell;lia. }
intros(A & C);exact(conj(Pass _ (or_introl eq_refl) A)(Pass _ (or_intror eq_refl) C)).
Qed.
End Qz2224.

Module Qz2225.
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
Import Qz472 Qz21e4 Qz2224 Qz319 Qz3 Qz2f5 Qz1 Qz13c6 Qz2df Qz352 Qz1bf Qz2b2 Qze5 Qzd8a Qz31a Qz45b Qz17 Qz90 Qz10 Qzef9 Qz7e Qz50 Qz13e8 Qz1919 Qz5 Qz1cd2 Qzc.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qz1cd3.

(* The exception handler only needs three globals, independently of
   stack placement or the location of the storage key. *)
Lemma simple2_linked_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec tx msg:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
let Q:=fun y=>call_records a y tx msg /\heap_in_range y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
call_records a y tx msg /\heap_in_range y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->call_records a out tx msg.
Proof.
intros Live Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (I & R & St).
split;[exact(call_records_trans a x y tx msg I(call_records_frame x y tx msg SF))|].
split;[apply(same_heap_range x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
destruct(Body h y r Visit Eq Eval Good)as(C & H).
split;[exact C|split;[exact H|]].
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
- exact(proj1(Pcl z (set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz & Range & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(call_records_trans a z out tx msg Qz _).
refine(call_records_trans z u out tx msg _ (call_records_frame u out tx msg End)).
refine(linked_low z u tx msg Tx Msg Range D B _ _).
+ apply Keys;cbn;tauto.
+ intros loc Hi;apply Words;lia.
Qed.

Local Example store_in_simple2:List.In 85 simple2_ops. Proof. now left. Qed.
Definition sstore_linked_dispatch {F}:=@simple2_linked_dispatch F 85 store_in_simple2.
End Qz2225.

Module Qz2226.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz21e4 Qz2224 Qz1d6f Qz2149 Qz2225 Qz109f Qz319 Qz3 Qz2f5 Qz352 Qz1bf Qz46 Qze5 Qz4d Qz4c Qz2bf Qz31a Qz45b Qz45f Qz1c2b Qz195d Qz17 Qz946 Qz944 Qz2ff Qz945 Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz51 Qz466 Qz1233 Qz5 Qz100d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Definition destruct_leaf p:=neutral_statement p ||
match p with Store a e=>slot_write [104] a e|_=>false end.
Definition destruct_writers:=List.map strlit ["warm_address";"is_account_alive";"get_account";
"move_ether";"emit_transfer_log";"htab_set"].
Definition destruct_calls f:=arithmetic_reader 8 f ||
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f ||
bool_decide(f=strlit "to_address_masked") ||member_name destruct_writers f.
Lemma destruct_checked:invariant_check destruct_leaf destruct_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma destruct_leaf_heap {F}(h x z:state 64 F) ev q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
destruct_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->operand_heap x z.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(conj(proj2(store_keeps_bindings _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma destruct_active:keeps_key(strlit "ev")leaves_active opcode=true.
Proof. vm_compute;reflexivity. Qed.

Lemma destruct_quiet:List.forallb evm_quiet_fn destruct_writers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem destruct_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h P destruct_leaf destruct_calls M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(destruct_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply bool_decide_spec in Mask;subst f.
exact(Move x z Mx(binding_heap x ev (strlit "to_address_masked") args 0 body ls rt o z eq_refl Mx Fr (Active site x L) En Body Flow)Px).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.


(* All other calls and the final running flag store preserve low words.
   Only successful writer calls can change the linked rows. *)
Theorem destruct_dispatch_records {F} main(start s t:state 64 F)ev rec tx msg lower:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->heap_in_range s ->
lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros M Stack Site Fetch Fr Gap Low Tx Msg Range Time Writers Run.
refine(simple2_linked_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec tx msg
Stack Site Fetch (path_mapped _ _ _ _ M Site) Fr Gap Low Tx Msg _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as Gl.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact(proj1 Stack)).
enough(heap_in_range y /\call_records s y tx msg)by tauto.
refine(destruct_flow h y ev (fun u=>heap_in_range u /\call_records s u tx msg) r lower
(path_mapped _ _ _ _ M Hit) Ev Fr _ _ _ Eval Good End).
- intros x z Mx (G & D & B & W) (Hx & Rx).
split;[apply(same_heap_range x z);[now rewrite G|exact Hx]|].
exact(call_records_trans s x z tx msg Rx(linked_low x z tx msg Tx Msg Hx D B ltac:(now rewrite G) W)).
- intros q f args x p ls rt v z In At Here (Hx & Rx).
exact(Writers h q f args x p ls rt v z Hit Eq In At Here Hx Rx).
- split;[apply(same_heap_range s h);[now rewrite Gl|exact Range]|exact(call_records_frame s h tx msg Eq)].
Qed.
End Qz2226.

Module Qz2227.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b62 Qz21e7 Qz5dc Qz1250 Qzdb Qz3 Qz2f5 Qz1b64 Qz1b63 Qz2f4 Qz352 Qz46 Qze5 Qzd8a Qz17 Qz1adc Qz2ff Qz78e Qz10a8 Qz19d Qz31f Qz7e Qz5 Qz1afc Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

(* The vector data can be on the heap. Only the header and the frame slot
   need scratch protection through the emitter prefix. *)
Theorem emitter_band_word input ctxt s0 k en t ev hp ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
owned_merge_log en ev (fun p=>p=a \/p=(ev+n2w 88)%w) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi [Low|HighA] Layout Run.
{ exact(emitter_older_word input ctxt s0 k en t ev hp ret a D M Enter Fr Ev H Hi Low Layout Run). }
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t ret Me Run)as[Same|(x & b & ls & rt & v & y & At & E & Ex & Same)].
{ now rewrite(f_equal fst Same:memory t=memory en). }
assert(Here:calls_here ProofBatch0081.Qz1b64.log_site(strlit "log_append")ProofBatch0081.Qz1b64.log_args)by(split;reflexivity).
pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0081.Qz1b64.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0081.Qz1b64.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0081.Qz1b64.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:owned_merge_log x ev P).
{ destruct Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0081.Qz1b64.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0081.Qz1b64.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p).
{ intros p [->| ->];right;[exact HighA|rewrite Off;change(scratchStart<=w2n ev)in Pf;lia]. }
rewrite(f_equal fst Same:memory t=memory y).
rewrite(proj2(append_scratch_protected (set_locals ls(dec_clock x)) y ev entry h v P Mx Fr Ptr (proj2 Bound)
Band (or_intror eq_refl) Px Name Log Ex) a (or_introl eq_refl)).
exact(Keep a HighA).
Qed.
End Qz2227.

Module Qz2228.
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
Import Qz221e Qz221b Qz21e5 Qz221a Qz21e8 Qz21e7 Qz2227 Qz1f42 Qz319 Qzdb Qz3 Qz1afd Qz16f4 Qz46 Qze5 Qz1b09 Qzd8a Qz17 Qz2ff Qz10a8 Qz7e Qz5 Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem emitter_deletion input ctxt s0 k s en t ev rec tx msg hp ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log) en ->
frame_record ev ->active_child en ev ->full_packet s ev rec ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
emit_layout s ev tx msg ->log_header_frame s en ev ->covered_step s en tx msg ->
remaining_links en tx ->heap_in_range en ->
evaluate(function_body guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg /\ (forall tab,gas_cell s ev 136=Word tab ->
forall p,deletion_log_cells s tab ev p ->memory t p=memory en p).
Proof.
intros D start M Enter Fr Ev Packet H Msg Tx Seed Header Step Links (h & Ph & Lo & Max & Al) Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold en h z Ph Z)as Id;subst z.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split.
- destruct(transfer_log_frontier en t _ h ret (or_introl eq_refl) Me Ph Al Max Run)as(top & Stop & Align & More & Limit).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(emit_layout_coverage s en ev tx msg hp rec Fr Packet H Seed Header Cover)as Layout.
assert(Keep:forall p,record_word en tx msg p ->memory t p=memory en p).
{ intros p Watch.
refine(emitter_older_word input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max
(record_word_bound en tx msg h Ph ltac:(lia) ltac:(lia) p Watch) _ Run).
destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a [->| ->];apply Clear;auto. }
apply(covered_trans s en t tx msg Step).
intros u Pu;pose proof(heap_fold en h u Ph Pu)as Eq;subst u.
exists top;refine(conj Stop(conj More _)).
intros p W;left;exact(record_word_back en t tx msg h Links Ph Dom Byte Keep p W).
- intros tab Pub p Cell.
destruct Packet as(tab' & ok & on & oo & oc & size & stride & Pub' & R & Order & Own & _).
rewrite Pub in Pub';injection Pub' as <-.
refine(emitter_band_word input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max _ _ Run).
+ pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Cell as[->|[->|B]];try(right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(deletion_log_band s ev hp tab ok on oo oc size stride H R Order p B)as[Low|High];[left|right];lia.
+ destruct Own as(l & data & n & cap & Slot & (Data & Len & Size) & Low & Gap & Pos & Fit & End & Clear).
destruct Header as(A & Words).
exists l,data,n,cap;rewrite A;split;[exact Slot|split].
* unfold vector_words;rewrite !Words by(first[exact Slot|cbn;auto]);auto.
* refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros a [->| ->];apply Clear;[exact Cell|now left].
Qed.
End Qz2228.

Module Qz2229.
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
Import Qz2223 Qz221e Qz2226 Qz2228 Qz221b Qz221a Qz21e3 Qz109f Qz319 Qzdb Qz3 Qz2f5 Qz1afd Qz352 Qze5 Qz1b09 Qzd8a Qz22 Qz17 Qz2ff Qz31f Qz7e Qz51 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz162.
Import Qz21e5.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Definition deletion_prefix {F}(s x:state 64 F)ev tx msg :=
covered_step s x tx msg /\ (forall tab,gas_cell s ev 136=Word tab ->
forall p,deletion_log_cells s tab ev p ->memory x p=memory s p).

Lemma deletion_prefix_data {F}(s x y:state 64 F)ev tx msg:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
deletion_prefix s x ev tx msg ->deletion_prefix s y ev tx msg.
Proof.
intros D A B (Cov & Cells);split.
- exact(covered_trans s x y tx msg Cov (covered_data x y tx msg D A B)).
- rewrite(f_equal fst D:memory y=memory x);exact Cells.
Qed.

Lemma deletion_emit_call input ctxt s0 k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start opcode h ->frame_record ev ->active_child h ev ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->emit_layout s ev tx msg ->log_header_frame s x ev ->
sourceBase<=w2n bs ->indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h q x ->calls_here q(strlit "emit_transfer_log")args ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
deletion_prefix s x ev tx msg ->heap_in_range z /\deletion_prefix s z ev tx msg.
Proof.
intros D start Root Fr Ev H Msg Tx Packet Seed Header Floor Tables Trail Here En Call Pre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(lreach_reached _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active At))Ev)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct Tables as((top & old & fresh & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _) & _ & _ & Links).
assert(Range:heap_in_range y).
{ exists top;split;[exact Ptr|split;[lia|exact(conj Hi A)]]. }
destruct(deletion_prefix_data s x y ev tx msg eq_refl eq_refl eq_refl Pre)as(Cov & Cells).
destruct(emitter_deletion input ctxt s0 k s y z ev rec tx msg hp v D M
(reached_trans _ _ _ _ _ _ Root Into) Fr Ex Packet H Msg Tx Seed Header Cov
(mark_links_data x y tx eq_refl eq_refl eq_refl (marked_links x tx Links)) Range Call)as(Post & Keep).
destruct(transfer_log_frontier y z _ top v (or_introl eq_refl) Mx Ptr A Hi Call)as(fin & Stop & Align & More & Limit).
split;[exists fin;split;[exact Stop|split;[lia|exact(conj Limit Align)]]|].
split;[exact Post|intros tab Pub a Cell].
exact(eq_trans(Keep tab Pub a Cell)(Cells tab Pub a Cell)).
Qed.
End Qz2229.

Module Qz222a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qz441 Qz440 Qz9b7 Qz3 Qz4ac Qz437 Qz2f4 Qz6b6 Qz22 Qz6c0 Qz444 Qz17 Qz946 Qz942 Qz1aa4 Qz60f Qz13bc Qz19d Qz7e Qz13bb Qz1a3 Qz5 Qzee9 Qz1d.
Open Scope N_scope.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example opcode_scratch_checker:
excludes_site sp_unsafe neutral opcode=true /\
check_live false opcode=true /\directly_safe opcode.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst evaluate.

Theorem opcode_witness_scratch_cap {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached opcode en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed & Mark).
destruct opcode_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order opcode en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.



Theorem returning_opcode_witness_separate input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start opcode en ->
reached opcode en after_block_read s ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
pose proof(Qz437.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(opcode_witness_scratch_cap en s (w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(reached_account_witness_heap start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D)as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(reached_witness_high_cell input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp (proj2 Range) Releases Pairs Low Buf ltac:(lia)Run).
Qed.


Theorem destruct_witness_cell input ctxt initial k en a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start opcode en ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
forall root s t result,reached opcode en root s ->
evaluate(root,s)=(result,t) ->lower<=clock t ->returning_witness_read_cell root s a.
Proof.
intros D start U P At High Order root s t result Site Run Cut x y rv Path Read.
exact(returning_opcode_witness_separate input ctxt initial k en x y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Path Run Read))
At (reached_trans _ _ _ _ _ _ Site Path) High Order Read).
Qed.
End Qz222a.

Module Qz222b.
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
Import Qz1d6c Qz222a Qz221b Qzdb Qz3 Qz1d59 Qz437 Qz1bf Qz46 Qz22 Qz17 Qz946 Qz13a3 Qz1aa4 Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).



Definition header_watch (ev l p:word 64):=
p=(ev+n2w 88)%w \/exists i,List.In i [0;8;16] /\p=(l+n2w i)%w.

Lemma watch_header {F}(s t:state 64 F)ev l:
gas_cell s ev 88=Word l ->
(forall p,header_watch ev l p ->memory t p=memory s p) ->log_header_frame s t ev.
Proof.
intros Slot Keep;split;[apply Keep;now left|].
intros q Q i I;rewrite Slot in Q;injection Q as <-;apply Keep;right;exists i;auto.
Qed.

Definition prefix_watch (ev rec l p:word 64):=
header_watch ev l p \/p=(ev+n2w 136)%w \/
(scratchStart<=w2n p /\w2n rec<=w2n p /\w2n p+8<=w2n ev).

Lemma header_witness input ctxt initial k main start (h o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached main start frame_dispatch_call o ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,prefix_watch ev rec l p ->scratchStart<=w2n p /\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w) /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
returning_witness_read_cell q x p.
Proof.
intros D boot Sys Hit U P Site Eq (N & ((Exec & Packet & Bank & Slot) & _) & _) Time p Watch.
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
destruct Packet as((tab & keys & nodes & ord & max & size & stride & _ & _ &
(Low & O & Nk & Kt & Te) & (l0 & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _) & _).
rewrite Slot in Read;injection Read as <-;specialize(Head l Slot).
destruct(nested_frame_geometry _ _ _ N)as(((Pf & Roof & _) & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Band:w2n sp<=w2n p /\scratchStart<=w2n p /\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w)).
{ destruct Watch as[[->|(i & I & ->)]|[->|(Hp & Rp & Ep)]].
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now left]].
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|left;lia]].
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now right]].
- split;[lia|split;[exact Hp|left;exact Ep]]. }
destruct Band as(Below & Hi & Place);split;[exact Hi|split;[exact Place|]].
apply(destruct_witness_cell input ctxt initial k h p lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exists fp,sp;auto.
Qed.
End Qz222b.

Module Qz222c.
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
Import Qz222b Qzdb Qz1afd Qze5 Qz1b09 Qz1b0a Qz67b Qz162.
Open Scope N_scope.

(* A scratch node is between the continuation and the log header.
   A relocated node instead belongs to the reserved heap segment. *)
Lemma deletion_cell_location {F}(s:state 64 F)ev rec l hp tab a:
full_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->
gas_cell s ev 88=Word l ->gas_cell s ev 136=Word tab ->
deletion_log_cells s tab ev a ->
prefix_watch ev rec l a \/
exists b len,relocated_segment s ev b len /\contained_word b len a.
Proof.
intros P Fr H Slot Pub Cell.
pose proof P as(tab0 & ok & on & oo & oc & size & stride & Pub0 & R & Order & Own & Rec & Head & _).
rewrite Pub in Pub0;injection Pub0 as <-.
destruct Cell as[->|[->|B]];[left;left;now left|left;right;now left|].
destruct(deletion_log_band s ev hp tab ok on oo oc size stride H R Order a B)as[Low|High].
- right;refine(packet_heap_reserved s ev rec hp a (full_pair s ev rec P) Fr H _ Low).
left;exists tab;exact(conj Pub(or_intror(or_intror B))).
- left;right;right.
destruct Own as(l' & data & n & cap & Read & _ & _ & Gap & _).
rewrite Slot in Read;injection Read as <-;specialize(Head l Slot).
destruct Order as(Lo & ON & NK & KT & TE).
destruct B as[Header|(ns & c & Small & V & C & Range)];[lia|].
destruct R as(keys & nodes & ord & pos & next & root & tag & cap' & (_ & Hd & Lay & _) & _ & _ & _ & _ & _ & _ & Cb & _ & _ & _ & _ & _ & _ & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(VN:gas_cell s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-.
destruct Place as[(_ & -> & _)|(_ & _ & End & h & Ptr & Bound & Max)].
+ lia.
+ change(w2n h<=scratchStart)in Max.
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.
End Qz222c.

Module Qz222d.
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
Import Qz993 Qzd6b Qz21e4 Qz6b5 Qzdb Qz3 Qz1 Qz994 Qz171d Qz46 Qz183 Qz11fa Qz17 Qz50 Qzefa Qzefd Qz1a52 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1a91 Qz6b0 Qz162 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma call_records_set {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/
exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh /\leaf_table_slot s tx(record_offset spec)(table_address item)) ->
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "t")(table_address item) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
call_records s t tx msg.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec & _ & _ & I & _)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_segment en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)(proj2(proj1 Group item In)) b len Ob) Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Exit,<-Entry;exact D.
- change(be(state_frame t)=be(state_frame s));rewrite Exit,<-Entry;exact B.
- unfold gas_cell;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
assert(Ne:table_address item<>table_address q).
{ destruct Where as[Old|[W|(sp & Sp & Off & It & Sl)]].
- rewrite map_app in ND;exact(nodup_app_distinct old fresh item q (proj1(nodup_app_inv _ _ ND)) Old Iq).
- intro E;apply(nodup_app_distinct (old++fresh) warm q item ND (in_or_app _ _ _ (or_intror Iq)) W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member _ Sl (proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Lemma call_records_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset spec)name,s)=(None,t) ->
call_records s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(call_records_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.

Lemma call_records_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
call_records s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(call_records_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End Qz222d.

Module Qz222e.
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
Import Qz1cb5 Qz993 Qz2a0 Qz21e4 Qz222d Qz1efb Qz9b7 Qzd62 Qz3 Qz1 Qz436 Qz22 Qz116e Qz1158 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qze93 Qz1aaa Qz2ff Qz60f Qzcfa Qz7e Qz50 Qz1a3 Qzdea Qzd6c Qz1183 Qz5 Qz1d Qz6b0 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).

Definition records_effect(s t:state 64 F):=RM t /\call_records s t tx msg.
Lemma records_frame(s t:state 64 F):RM s ->state_frame t=state_frame s ->records_effect s t.
Proof. intros R E;exact(conj(proj1(query_frame bs pl rows n bo arr tx log builder msg fence first s t R E))(call_records_frame s t tx msg E)). Qed.
Lemma records_trans(s u t:state 64 F):records_effect s u ->records_effect u t ->records_effect s t.
Proof. intros(_ & A)(B & C);exact(conj B(call_records_trans s u t tx msg A C)). Qed.
Lemma records_heap_words(s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->records_effect s t.
Proof. intros A B H D E Keep;exact(conj B(call_records_heap s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma records_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
records_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T & _) & K).
split;[split;[exact T|]|exact K].
exact(call_records_read s t bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key
R T (or_introl eq_refl) (or_introl eq_refl) M A Run).
Qed.
Local Abbreviation Q:=records_effect.
Local Abbreviation Move:=records_frame.
Local Abbreviation Join:=records_trans.

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma records_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma records_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(records_mark true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(records_mark false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(records_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.

Theorem account_records_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(records_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(records_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(records_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(records_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account) s Ms _
en last key v At (proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(account_block_key_frame_k s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(records_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
End Qz222e.

Module Qz222f.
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
Import Qz464 Qz222e Qz3 Qz1 Qz436 Qz22 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz1a3 Qz1161 Qzd6c Qz1183 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Import ListNotations.
Theorem alive_records_effect input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
records_effect bs pl rows n bo arr tx log builder msg fence first en t.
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
assert(Mid:records_effect bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(records_trans bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(records_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_is_account_alive) en Me _
x y key _ At (proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp)
(account_block_key_frame_k en x bs key eq_refl Kb) eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(records_heap_words bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(records_trans bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp & _ & _ & _ & Hp & _).
pose proof(runtime_tables_data y last bs pl rows n bo arr tx log builder msg fence first (proj1 Mid) Data Dom Byte)as Tlast.
lazymatch goal with |- records_effect _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>
refine(records_trans bs pl rows n bo arr tx log builder msg fence first y last fin _
(records_frame bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl)) end.
refine(records_heap_words bs pl rows n bo arr tx log builder msg fence first y _ hp (proj1 Mid)
Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.

Import Qz1d74 Qz1192 Qzdfe Qz4b.
Theorem alive_lookup_effect input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,storage_key_order bs tx ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
has_word en(strlit "addr")key ->lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM.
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
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R & Cache & I).
pose proof(scoped_optional_high input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P ltac:(lia) Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(lookup_indexes_data y);assumption.
Qed.
End Qz222f.

Module Qz2230.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1be Qz1d6c Qzd62 Qz1be5 Qzdff Qz3 Qz1cad Qz46 Qz11f8 Qz1c9a Qzf69 Qzf23 Qz1b92 Qz17 Qzf6f Qz13a3 Qzed6 Qz94d Qz11d3 Qz1a5 Qz7e Qz5 Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Lemma destruct_pop {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key bd ls rt v:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Qz7e.entry_call s (strlit "stack_pop")[] bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b (set_var key v(set_locals(locals s)z)).
Proof.
intros Ms (N & Ix & LF & LH) Entry Body.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation (panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s root stack ev rec tail l bs tx msg fence first Ms N(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt (Some(panSem.Return v)) z (reached_root _ _)(conj Lx Cx)Entry Body Logic.I)as(Lz & Cz).
destruct(banked_stack_invocation (panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s o ev rec(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Ms Fr Gap Se(conj eq_refl eq_refl)s bd ls rt (Some(panSem.Return v)) z (reached_root _ _)(conj(proj1 Lx)Ox)Entry Body Logic.I)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma destruct_mask {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key es bd ls rt v:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Qz7e.entry_call s (strlit "to_address_masked")es bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b (set_var key v(set_locals(locals s)z)) /\v=ValWord(ev+n2w 240)%w.
Proof.
intros Ms (N & Ix & LF & LH) Entry Body.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Entry as(vs & A & L & _).
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
split;[|reflexivity].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma destruct_stack {F} (s z o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p:
checked_effects(effect_function stack_effect 2)p=true ->
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(p,s)=(None,z) ->
mapped z /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z.
Proof.
intros C M (N & I & LF & LH) E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof(checked_stack_keep s z o root stack ev rec tail l bs tx msg fence first p 2 None C M N I E Logic.I)as J.
pose proof(indexed_stack_phrase_flow p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first C M Fr(conj(proj1 LF)LH)E Logic.I)as K.
pose proof(linked_phrase_flow p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b C M Fr LF E Logic.I)as L.
exact(conj(mapped_preserved _ _ _ _ E M)(conj N(conj J(conj L(proj2 K))))).
Qed.
End Qz2230.

Module Qz2231.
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
Import Qz18a Qz2a0 Qz1d6c Qz21e4 Qz222d Qz1d72 Qzd62 Qzdb Qz3 Qz1 Qzf0f Qzd91 Qze5 Qzd8a Qz17 Qz13a3 Qz2e4 Qz50 Qz843 Qz684 Qzd6c Qz5 Qz9fd Qz6b0 Qz152 Qzda Qzd66.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.


Definition warm_event {F}(s t:state 64 F) tab addr:Prop:=
state_frame t=state_frame s \/
exists en fin rv,state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")addr /\has_word en(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin).

Lemma warm_event_frame {F}(s t en fin:state 64 F)tab addr:
state_frame en=state_frame s ->state_frame t=state_frame fin ->
warm_event en fin tab addr ->warm_event s t tab addr.
Proof. unfold warm_event;intros E Fm;rewrite <-E,Fm;trivial. Qed.

Lemma warm_address_event {F}(s t:state 64 F) ev r addr ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
warm_event s t (table_address r) addr.
Proof.
intros Fr M Ev S168 Addr Run.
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
right;exists en,fin,rv;exact(conj eq_refl(conj(eq_trans EndFrame Inner)(conj eq_refl(conj eq_refl(conj eq_refl SetCall))))).
Qed.

Lemma warm_after_event {F}(s t:state 64 F) ev r addr c ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
warm_event s t (table_address r) addr.
Proof.
intros Fr M Ev S168 Addr C Run.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
exact(warm_event_frame s t en fin _ _ eq_refl(eq_trans EndFrame Inner)
(warm_address_event en fin ev r addr rv Fr M Ev S168 eq_refl WCall)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;now left.
Qed.

Lemma bal_warm_records {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
call_records s t tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr C E Post.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_event_frame s t en z _ _ eq_refl Ft
(warm_after_event en z ev a (ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(call_records_frame s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(gas_cell s msg 152=Word(table_address item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(call_records_set s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End Qz2231.

Module Qz2232.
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
Import Qz1d6c Qz21e4 Qz222d Qz20d2 Qz2231 Qzd62 Qzdb Qz3 Qz1 Qzd91 Qz46 Qz17 Qz13a3 Qz115a Qzd6c Qz1a70 Qz5 Qz9fd Qz1d6b Qz6b0 Qzd66 Qz4b.
Import Qz1d76 Qz1192 Qz9ec.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.



Lemma destruct_warm {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b rv:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\call_records s t tx msg /\
(forall x,w2n heap_limit<=w2n x ->memory t x=memory s x).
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
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(warm_address_rj2 s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr
Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_ & Post & It).
pose proof(warm_address_cache s t ev bs pl rows n bo arr tx log builder msg fence first (block_key_address bs) a _ rv
Fr RM (proj1(proj2(proj1 LH))) M Act S168 S152 Addr E)as Cache.
refine(conj (conj Post(conj Cache It))(conj _ (warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(warm_address_event s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(call_records_frame s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(gas_cell s msg 152=Word(table_address item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(call_records_set s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End Qz2232.

Module Qz2233.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz21e4 Qz222f Qz2226 Qz2230 Qz2232 Qz109f Qz101c Qz319 Qzdff Qz3 Qz1 Qz13d6 Qz16f1 Qz436 Qz1bf Qz46 Qz93e Qz1017 Qz17 Qz18 Qz13a3 Qzed6 Qz2ff Qz60f Qz1686 Qz100e Qz31f Qz7e Qz115a Qzf17 Qz50 Qz51 Qz684 Qz1684 Qz1a3 Qzd6c Qz5 Qz100d Qz1d Qz4b.
Import Qz1192.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import ListNotations.
Definition destruct_paid:=Eval cbv [Qz18.site function_body guestFn_op_selfdestruct body] in Qz18.site [right_seq;nested;nested;nested;nested;right_seq;right_seq] opcode.

Import Qz464 Qz1d6d Qz16f5 Qz1688 Qz1a6 Qzdb Qzd8a.
Lemma paid_charge_words {F}(m d:state 64 F) ev args:
mapped m ->active_child m ev ->
evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->
forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay x H1 H2.
destruct(returning_local_call m d None _ _ Pay)as(p & ls & rt & v & z & En & Run & Eq & _).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f5.charge_lookup)as ->.
rewrite(f_equal (@memory 64 _) Eq:memory d=memory z).
exact(proj2(charge_gas_frame (set_locals ls(dec_clock m)) z ev v A Run)x H1 H2).
Qed.

Lemma destruct_paid_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site f args ->
List.In f destruct_writers ->
exists d,mapped d /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d /\
has_word d(strlit "beneficiary")(ev+n2w 240)%w /\
(forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h destruct_paid d /\lreach destruct_paid d site x.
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
exists d;refine(conj Md(conj Bd(conj Ad(conj _ (conj Path Next))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Es:active_child s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:active_child u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:active_child m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
pose proof(proj2(operand_words s ev (strlit "stack_pop") [] 1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I))as PopW.
pose proof(proj2(operand_words u ev (strlit "to_address_masked") _ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I))as MaskW.
assert(Hs:memory s=memory h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>
exact(f_equal fst(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) h s _ (proj1 M) Stat)) end. }
assert(Hm:memory m=memory y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>
exact(f_equal fst(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) y m _ (proj1 My) Adj)) end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:operand_untouched ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(paid_charge_words m d ev _ Mm Em Pay loc (Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),Hm.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),Hs;reflexivity.
Qed.

Lemma destruct_warm_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x /\
has_word x(strlit "beneficiary")(ev+n2w 240)%w /\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B At Here.
destruct(destruct_paid_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here (or_introl eq_refl))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold destruct_paid in Next.
apply lreach_seq_inv in Next;destruct Next as[[-> _]|[Branch|(later & _ & No)]];[contradiction| |].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
apply lreach_if_inv in Branch;destruct Branch as[[-> _]|(flag & _ & Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(call_leaf _ _ _ _ _ Step)as(-> & ->).
exact(conj Bd(conj Ad(eq_sym(proj2 Here)))).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.


Lemma destruct_warm_entry {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:
mapped x ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
w2n sponge_frontier<=w2n bs ->
has_word x(strlit "beneficiary")(ev+n2w 240)%w ->
Qz7e.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")] body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
heap_in_range z /\call_records x z tx msg /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\(forall p,w2n heap_limit<=w2n p ->memory z p=memory x p).
Proof.
intros Mx Bx Floor Addr En Run.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(destruct_warm y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run)as(R & W & High).
refine(conj _ (conj(call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl)W)(conj R High))).
destruct (proj1 R) as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.

Lemma destruct_warm_return {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
heap_in_range z /\call_records x z tx msg /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\(forall p,w2n heap_limit<=w2n p ->memory z p=memory x p).
Proof.
intros M B Floor At Here En Run.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
exact(destruct_warm_entry x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Bx Floor Addr En Run).
Qed.

Theorem destruct_after_warm {F} main(start s t:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.tl destruct_writers) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros M Site Fetch B Floor Time Writers Run.
pose proof B as(N & (X & _) & (Stack & RM & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct RM as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]]. }
change(w2n hp<=scratchStart)in Lim.
refine(destruct_dispatch_records main start s t ev rec tx msg lower M Stack Site Fetch Fr Gap
(executing_stack_floor s ev rec(proj1 X)) ltac:(lia) ltac:(lia) Range Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
- destruct(destruct_warm_return h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z
(path_mapped _ _ _ _ M Hit)(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here En Call)as(H & R & _).
exact(conj H(call_records_trans s x z tx msg Rx R)).
- exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound).
Qed.

Lemma destruct_alive_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\has_word x(strlit "beneficiary")(ev+n2w 240)%w /\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B Floor At Here.
destruct(destruct_paid_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here
(or_intror(or_introl eq_refl)))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold destruct_paid in Next.
apply lreach_seq_inv in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
assert(Post:lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\has_word u(strlit "beneficiary")(ev+n2w 240)%w).
{ destruct(ifskip_none _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(returning_local_call d u None _ _ Call)as(p & ls & rt & v & z & En & Run & Eq & Loc).
destruct(destruct_warm_entry d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & _ & R & _).
split;[apply(lookup_indexes_data z);[exact R|exact(f_equal (@memory_globals _)Eq)|exact(f_equal (@memaddrs 64 _)Eq)|exact(f_equal (@be 64 _)Eq)]|].
unfold has_word;rewrite Loc;exact Ad.
- destruct Bd as(_ & _ & (_ & R & _) & LH).
exact(conj (proj1 LH) Ad). }
apply Qz1017.lreach_dec in Later;destruct Later as[[-> _]|(orig & _ & Alive)];[contradiction|].
apply lreach_deccall_inv in Alive;destruct Alive as[[-> ->]|(p & ls & rt & v & z & _ & _ & _ & _ & No)].
- destruct Post as(R & Key).
split;[apply(lookup_indexes_data u);[exact R|reflexivity|reflexivity|reflexivity]|].
split;[|exact(eq_sym(proj2 Here))].
exact(has_word_set_other u u (strlit "originator") (strlit "beneficiary") orig _ ltac:(discriminate) Key).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);vm_compute;reflexivity.
Qed.


Theorem destruct_after_alive input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.tl(List.tl destruct_writers)) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Floor Time Writers Run.
refine(destruct_after_warm main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(destruct_alive_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh
(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here)as((R & Cache & I) & Addr & ->).
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ Mh Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as(((Pf & Rf & _) & _) & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(read_indexes_state_frame x y bs tx eq_refl I)as(Tx & Bl).
destruct(alive_records_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Call Bound Floor (ev+n2w 240)%w (or_introl(conj Tx(conj Hi Fit))) (or_introl(conj Bl(conj Hi Fit))) eq_refl
(runtime_msg_state_frame x y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Post & W).
split;[|exact(call_records_trans s x z tx msg Rx(call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl)W))].
destruct Post as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End Qz2233.

Module Qz2234.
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
Import Qz1d6c Qz2226 Qz2233 Qz21c8 Qz101c Qzdb Qz3 Qz2f5 Qz1 Qz352 Qz16f1 Qz436 Qz46 Qzd8a Qz1ebf Qz1192 Qz1a8a Qz1017 Qz17 Qz18 Qz13a3 Qz2e4 Qz31f Qz7e Qz50 Qz51 Qz684 Qz1684 Qz5 Qz100d Qz152 Qzda Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Definition destruct_alive:=Eval cbv [Qz18.site destruct_paid] in Qz18.site [right_seq;nested] destruct_paid.

Lemma destruct_origin (h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
target_location o ev msg bs ->w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site f args ->List.In f (List.tl destruct_writers) ->
exists y key,mapped y /\lookup_indexes y bs pl rows n bo arr tx log builder msg fence first /\
has_word y(strlit "beneficiary")(ev+n2w 240)%w /\has_word y(strlit "originator")key /\
separated_block_account_key bs key /\reached opcode h destruct_alive y /\lreach destruct_alive y site x.
Proof.
intros M Eq B (pm & key & Ptr & Cell & Key & Loc) Floor At Here In.
destruct(destruct_paid_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here
(or_intror In))as(d & Md & Bd & Ad & Keep & Path & Next).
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
assert(Post:lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\
has_word u(strlit "beneficiary")(ev+n2w 240)%w /\gas_cell u msg 32=gas_cell d msg 32 /\
(forall p,w2n heap_limit<=w2n p ->memory u p=memory d p)).
{ destruct(ifskip_none _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(returning_local_call d u None _ _ Call)as(p & ls & rt & v & z & En & Run & End & Locals).
destruct(destruct_warm_entry d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & W & J & High).
split;[apply(lookup_indexes_data z);[exact J|exact(f_equal (@memory_globals _)End)|exact(f_equal (@memaddrs 64 _)End)|exact(f_equal (@be 64 _)End)]|].
split;[unfold has_word;rewrite Locals;exact Ad|].
unfold gas_cell;rewrite(f_equal (@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(J & Au & Msg & High).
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
refine(conj _ (conj _ (conj Key (conj _ Alive)))).
3:{ unfold destruct_paid in Path.
lazymatch type of Path with reached _ _ (Seq ?q (Dec ?name ?sh ?e ?tl)) _=>
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;
exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl)) end. }
- exact(has_word_set_other u u (strlit "originator") (strlit "beneficiary") (ValWord key) _ ltac:(discriminate) Au).
- exact(has_word_set_same u u _ _).
Qed.
End Qz2234.

Module Qz2235.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz993 Qz2a0 Qz1185 Qz3 Qz1 Qz1d74 Qz436 Qz115b Qz22 Qz1170 Qz116d Qz116e Qz1189 Qz1159 Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qze93 Qz1f9b Qz2ff Qz60f Qzcfa Qz7e Qz1187 Qz115a Qzf17 Qz50 Qz684 Qz1a3 Qzdea Qzd6c Qz5 Qz1d Qz9ec Qz6b0 Qz162 Qzde9.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem scoped_heap_prestate input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R st ->linked_account_reads st tx ->heap_block_read st bs target ->linked_code_cache st tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start At0 U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv (reached_root block_lookup_tail st) (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply runtime_msg_state_frame;[exact Eq|exact Tables]|exact(conj(linked_cache_state_frame st last _ _ Eq Cache)(read_indexes_state_frame st last _ _ Eq(conj Acc(forget_block_read_position st bs target Block))))].
- pose proof(runtime_msg_state_frame st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(heap_block_read_returns_index en fin bs pl rows n bo arr tx log builder msg fence first target v Re(heap_block_read_frame st en bs target Entry Block) Me Key Mark)as(Rf & Bf).
pose proof(block_mark_keeps_account_index en fin bs pl rows n bo arr tx log builder msg fence first v Re (account_reads_frame st en tx Entry Acc) Me Mark)as Af.
pose proof(block_account_mark_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(linked_cache_state_frame st en _ _ Entry Cache) Me Mark)as Cf.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(scoped_witness_read_indexes input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qz1a3.reached_trans _ _ _ _ _ _ At0 AtW)U P (runtime_msg_state_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(read_indexes_state_frame fin before _ _ Next(conj Af Bf))(linked_cache_state_frame fin before _ _ Next Cf) Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rw]|exact(conj(linked_cache_state_frame done_ last _ _ Exit Cw)(read_indexes_state_frame done_ last _ _ Exit Iw))].
Qed.

(* The high-key branch of optional_account_indexes, scoped to get_account_optional with a direct reach from start. *)
Theorem scoped_optional_heap input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock result ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx buf ->heap_account_read true ex tx target ->heap_block_read ex bs target ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
runtime_message_tables result bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache result tx buf /\read_indexes result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C A B Order Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(returning_sequence(mark_read_call 8 "addr")_ ex result rv eq_refl Run1)as(after & Mark & Tail).
assert(AtA:reached Qz1d.entry_call start(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(function_body guestFn_get_account_optional)ex(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:state_frame mark=state_frame ex)by reflexivity.
assert(Ca:linked_code_cache after tx buf).
{ exact(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(heap_account_read_mark true mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_account_read_frame true ex mark tx target Entry A) Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_heap_block mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_block_read_frame ex mark _ _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj(forget_account_read_position false after tx target Aa)(forget_block_read_position after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(heap_account_read_mark false m z bs pl rows n bo arr tx log builder msg fence first target Rm (heap_account_read_frame false after m tx target Fm Aa) M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_heap_block m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(heap_block_read_frame after m _ _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(scoped_heap_prestate input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qz1a3.reached_trans _ _ _ _ _ _ At Where) U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 Read TimeIn)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
Qed.

(* get_account on either key placement keeps the runtime tables, the code cache and the read indexes. *)
Theorem getter_cache_key input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->read_indexes s bs tx ->
storage_key_order bs tx ->has_word s(strlit "addr")target ->lookup_key s bs tx target ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache t tx buf /\read_indexes t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache u tx buf /\read_indexes u bs tx).
change(R t).
refine(returning_account_frame_k input ctxt s0 k(function_body guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(linked_cache_state_frame u v _ _ E Cu)|exact(read_indexes_state_frame u v _ _ E Iu)]].
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold heap_ptr_at in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(linked_cache_older_words u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ exact(read_indexes_block_words u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach Eq AddrP(Re & Ce & Ie)OptRun.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
destruct Mode as[(High & Fit)|(A & B)].
2:{ exact(scoped_optional_heap input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce
(heap_account_read_frame true s en tx target Eq A)(heap_block_read_frame s en bs target Eq B)Order(AddrP target Addr)OptRun). }
exact(scoped_optional_high input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End Qz2235.

Module Qz2236.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz1f42 Qzdb Qze58 Qz3 Qz1 Qz46 Qz17 Qzefa Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qzf76 Qz6b0 Qz162 Qz1175 Qzd66 Qz1173 Qz889 Qze55.
Import Qze51 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qz6b5 Qz18ab Qz1935.

Definition paid_read_slot {F}(s:state 64 F)bs tx tab:Prop:=
gas_cell s bs 72=Word tab \/gas_cell s tx 8=Word tab \/gas_cell s tx 40=Word tab.

Lemma paid_read_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->remaining_links s tx ->paid_read_slot s bs tx tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
transaction_fields_after_record t tx /\remaining_links t tx.
Proof.
intros Tables Order (St & Cr) Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Pick:exists r,List.In r((old++fresh)++warm) /\table_address r=tab /\
(List.In r old \/exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
gas_cell s tx(record_offset spec)=Word(table_address r))).
{ destruct Field as[B|T0].
- destruct(row_binding_member s bs (block_rows++[account_index_table]) old account_index_table Block
ltac:(apply in_or_app;right;cbn;auto))as(p & r & z & Eq & ((_ & Sc) & _)).
assert(In:List.In r old)by(rewrite Eq;apply in_elt).
exists r;split;[apply in_or_app;left;apply in_or_app;auto|].
change(gas_cell s bs 72=Word(table_address r))in Sc;split;[congruence|auto].
- assert(Spec:exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\gas_cell s tx(record_offset spec)=Word tab).
{ destruct T0 as[A|A];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];cbn[tx_rows List.In record_offset];auto 10. }
destruct Spec as(spec & I & Off & Cell).
destruct(row_binding_member s tx tx_rows fresh spec Tx I)as(p & r & z & Eq & ((_ & Sc) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|].
split;[congruence|right;exists spec;auto]. }
destruct Pick as(r & Ir & <- & Place).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L & Le & End).
unfold gas_cell;apply(W _ _ _ L Le End (proj1(apart_as_segments _ _)Away _ _ Own)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(reusable_set_high s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->(record_offset spec=24 \/record_offset spec=56) ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Member Offset (cap & q & P & Slot & Row).
unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(p & actual & z & Eq & ((_ & Sc) & _ & _)).
assert(InFresh:List.In actual fresh)by(rewrite Eq;apply in_elt).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));congruence).
subst actual.
assert(Apart:apart_from(instance_segments q)r).
{ destruct Place as[Old|(tag & Tag & Off & FieldR)].
- apply(proj2 Group r q Ir Iq);intro Same.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND.
apply(nodup_app_disjoint _ _ (table_address r) ND);[apply in_map;exact Old|rewrite Same;apply in_map;exact InFresh].
- refine(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first hp tag spec r q
Tables H Tag Member _ FieldR Ready Slot (proj1 Row)).
intros ->;lia. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)Apart b len Seg)C).
}
split;[refine(Keep _ _ _ St)|refine(Keep _ _ _ Cr)];cbn[tx_rows List.In record_offset];auto 10.
Qed.
End Qz2236.

Module Qz2237.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz993 Qzd6b Qzdf9 Qz464 Qz2a0 Qz21c2 Qz3 Qz1bf9 Qz1 Qz159 Qz1d73 Qz17e Qzdf8 Qzcfe Qzd57 Qz1155 Qz17 Qz4d0 Qz63 Qz1aab Qz1aa7 Qz2ff Qz196 Qz51 Qze6e Qzcfd Qzd6c Qzf0b Qz5 Qz9ec Qz6b0 Qz162 Qz1a2 Qz889 Qz4b.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Import Qz9fd Qz2236 Qz1f42 Qzdb Qz46 Qz1161 Qz1154 Qz1174 Qz1175 Qz1173.

Definition paid_fields {F}(x y:state 64 F)tx msg:Prop:=
gas_cell y msg 32=gas_cell x msg 32 /\transaction_fields_after_record y tx /\remaining_links y tx.

Lemma paid_fields_data {F}(x y z:state 64 F)tx msg:
paid_fields x y tx msg ->memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->
paid_fields x z tx msg.
Proof.
intros(E & Order & St & Cr) Data D B.
pose proof(f_equal fst Data:memory z=memory y)as W.
split;[unfold gas_cell;rewrite W;exact E|split].
- unfold transaction_fields_after_record,gas_cell;rewrite W;exact Order.
- split;[eapply linked_transaction_field_data;[| | |exact St]|eapply linked_transaction_field_data;[| | |exact Cr]];assumption.
Qed.

Theorem get_code_paid {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->remaining_links s tx ->paid_fields s t tx msg.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Order Links.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(paid_fields_data s s t tx msg (conj eq_refl(conj Order Links)) Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(runtime_tables_data s en _ _ _ _ _ _ _ _ _ _ _ _ Prefix Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(runtime_tables_data en entry _ _ _ _ _ _ _ _ _ _ _ _ Pre eq_refl eq_refl eq_refl)as Re.
destruct(evaluate_invariants _ _ _ _ Make)as(Dz & _ & Bz & _).
pose proof(runtime_storage_key_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ Re Lo Floor Gz Dz Bz Around)as Ck.
destruct(paid_fields_data s s entry tx msg (conj eq_refl(conj Order Links)) Before De Be)as(MsgE & Oe & St & Cr).
assert(He:heap_ptr_at entry hp)by(unfold heap_ptr_at;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Ptr).
assert(Hz:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite Gz;exact He).
destruct(old_owned_region_keeps_transaction_fields entry z bs pl rows n bo arr tx log builder msg fence first
hp hp buf 64 Re He Hz (N.le_refl _) (or_introl(active_key_region _ _ _ _ _ _ _ _ _)) Floor Dz Bz
ltac:(intros a _ Out;apply Around;lia))as(Cells & Transfer).
assert(Z:paid_fields s z tx msg).
{ split;[unfold gas_cell;rewrite Around;[exact MsgE|right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|split].
- apply(transaction_field_floor_frame entry z tx Oe);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10. }
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
pose proof(runtime_tables_data z u _ _ _ _ _ _ _ _ _ _ _ _ Ck eq_refl eq_refl eq_refl)as Ru.
pose proof Ru as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(returning_mark_read u mid 40 "k" tx _ buf (proj1 Mu) Ts Slot Key Write)as(e & f & v & T & K & V & E & Call & Fm).
assert(Me0:mapped e)by(unfold mapped;rewrite(f_equal code E:code e=code u),(f_equal memaddrs E:memaddrs e=memaddrs u);exact Mu).
pose proof(runtime_tables_data u e _ _ _ _ _ _ _ _ _ _ _ _ Ru
(f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E))as R0.
destruct(paid_fields_data s z e tx msg Z (f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E))as(M0 & O0 & L0).
assert(Slot0:paid_read_slot e bs tx (table_address item)).
{ right;right;unfold gas_cell;rewrite(f_equal memory E:memory e=memory u);exact(proj2 Slot). }
destruct(paid_read_fields e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 O0 L0 Slot0 Me0 T K V Call)as(W & _ & Rest).
pose proof(paid_fields_data s f mid tx msg (conj(eq_trans W M0)Rest)
(f_equal (@memory_globals F)Fm)(f_equal (@memaddrs 64 _)Fm)(f_equal (@be 64 _)Fm))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(paid_fields_data s mid t tx msg Imid All D B).
Qed.
End Qz2237.

Module Qz2238.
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
Import Qz993 Qzd6b Qz1a92 Qz1a87 Qzd62 Qzdb Qz3 Qz1 Qz16f4 Qz46 Qz17 Qz1aa4 Qzf17 Qz50 Qzd6c Qz5 Qz67b Qz6b0 Qz162 Qz1cb2.
Import Qzdea Qz51 Qz2237 Qz2236 Qz1f42 Qz6b5 Qz994 Qz1a88 Qzefa Qz9fd Qzd66 Qz1173 Qz1175 Qz889 Qze55 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(message_table_regions bs pl rows n bo arr tx log builder fence first).


Definition paid_effect (s t:state 64 F):Prop:=
RM t /\(transaction_fields_after_record s tx ->remaining_links s tx ->paid_fields s t tx msg).

Lemma paid_trans (s u t:state 64 F):paid_effect s u ->paid_effect u t ->paid_effect s t.
Proof.
intros(_ & A)(T & B);split;[exact T|intros O L].
destruct(A O L)as(W & Ou & Lu);destruct(B Ou Lu)as(V & Rest);exact(conj(eq_trans V W)Rest).
Qed.

Lemma paid_frame (s t:state 64 F):RM s ->state_frame t=state_frame s ->paid_effect s t.
Proof.
intros R E;split;[exact(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros O L;exact(paid_fields_data s s t tx msg(conj eq_refl(conj O L))
(f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)).
Qed.

Lemma paid_heap_words (s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->paid_effect s t.
Proof.
intros R T H D B Keep;split;[exact T|intros Order (St & Cr)].
destruct R as(q & old & fresh & warm & P & _ & _ & A & C & E & G & J & _ & _ & _ & Tx & _ & Group & _).
pose proof(heap_fold s hp q H P)as Eq;subst q.
destruct T as(stop & os & fs & ws & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tt & _ & Gt & _).
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
split;[apply(transaction_field_floor_frame s t tx Order);intros spec I;exact(Cells _ (Fit spec I))|].
assert(Transfer:forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec I (h & r & Ph & Slot & Tr).
pose proof(heap_fold s hp h H Ph)as Eq;subst h.
assert(SlotT:gas_cell t tx(record_offset spec)=Word(table_address r))by(now rewrite Cells by exact(Fit spec I)).
exists stop,r;split;[exact Pt|split;[exact SlotT|]].
assert(Mid:truncate_row t hp r).
{ apply(truncate_row_segments s t hp r Tr D B).
destruct(row_binding_member s tx tx_rows fresh spec Tx I)as(pre & item & post & Eq & ((_ & S0) & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(reusable_address_unique s hp hp item r(proj1(proj1 Group item In))(proj1 Tr));congruence).
subst item;intros b len a Seg Cell.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len Group In Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia. }
destruct(row_binding_member t tx tx_rows fs spec Tt I)as(pre & item & post & Eq & ((_ & S0) & _)).
assert(In:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(reusable_address_unique t stop hp item r(proj1(proj1 Gt item In))(proj1 Mid));congruence).
subst item;exact(conj(proj1(proj1 Gt r In))(proj2 Mid)). }
split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.

Lemma paid_set (s t e f:state 64 F) tab key rv:
RM s ->RM t ->mapped s ->state_frame e=state_frame s ->state_frame t=state_frame f ->
paid_read_slot s bs tx tab ->has_word e(strlit "t")tab ->has_word e(strlit "key")key ->
has_word e(strlit "value")(n2w 1) ->evaluate(function_body guestFn_htab_set,e)=(Some(panSem.Return rv),f) ->
paid_effect s t.
Proof.
intros R T M E Z Slot Tab K V Run;split;[exact T|intros O L].
destruct(paid_frame s e R E)as(Re & A);destruct(A O L)as(W & Oe & Le).
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite E;exact M).
assert(SlotE:paid_read_slot e bs tx tab)by(change(paid_read_slot(state_frame e)bs tx tab);rewrite E;exact Slot).
destruct(paid_read_fields e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Re Oe Le SlotE Me Tab K V Run)as(U & _ & Rest).
exact(paid_fields_data s f t tx msg(conj(eq_trans U W)Rest)
(f_equal (@memory_globals F)Z)(f_equal (@memaddrs 64 F)Z)(f_equal (@be 64 F)Z)).
Qed.
Lemma paid_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
paid_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T & K).
split;[|exact K].
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member s tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item)key (proj1 M) TG Slot A Run)
as(en & fin & ret & Tab & Key & V & Entry & Body & Exit).
exact(paid_set s t en fin _ _ _ R T M Entry Exit (or_intror(or_introl(proj2 Slot))) Tab Key V Body).
Qed.

Lemma paid_block_mark (s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
paid_effect s t.
Proof.
intros R T M Run.
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)as(pre & item & post & Parts & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & Tab & K & V & Body).
exact(paid_set s t en fin _ _ _ R T M Entry Exit (or_introl(proj2 Slot)) Tab K V Body).
Qed.
End Effects.
End Qz2238.

Module Qz2239.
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
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@paid_effect F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@paid_frame F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@paid_trans F bs pl rows n bo arr tx log builder msg fence first).

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma paid_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(paid_block_mark bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma paid_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(paid_mark bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(paid_mark bs pl rows n bo arr tx log builder msg fence first false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(paid_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.
Theorem account_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
paid_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(paid_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(paid_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(paid_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(paid_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account) s Ms _
en last key v At (proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(account_block_key_frame_k s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
End Qz2239.

Module Qz223a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz464 Qz21c4 Qz21c5 Qz1d6f Qz1d6d Qz21c6 Qz21c7 Qz1bbd Qz3 Qz2a5 Qzfc9 Qz2da Qzd91 Qze5 Qz2bf Qz1bed Qz45f Qz1c9a Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qzed4 Qz2ff Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz255 Qz5 Qz13e9 Qz1b14 Qz1a2.
Import Qzdb Qz1f24 Qz1197 Qz113c Qz5f Qz1be Qz46.
Import Qzf61.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Lemma setup_stack stmt (e:state 64 F) site f args:
mapped e ->(f=strlit "charge_gas" \/f=strlit "stack_pop") ->calls_here site f args ->
preserves_invocation stmt e Q site f args.
Proof.
intros M Kind Here x p ls rt r z At ((Reg & Cell) & Px) Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Cell)))as Ev.
assert(Check:stack_effect f=true)by(destruct Kind as[->| ->];reflexivity).
assert(Heap:operand_heap x z).
{ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct Kind as[->| ->].
- split;[|exact(conj D(conj B(catalog_slot_older_words x z (strlit "charge_gas") args p ls rt ev r eq_refl Mx Ev Fr Enter Run)))].
destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
apply fmap_eq_flookup;intro k;exact(preserves_key_sound k 5 (strlit "charge_gas") ltac:(vm_compute;reflexivity)
vs p ls rt Look (set_locals ls(dec_clock x)) z r(proj1 Mx) Run).
- destruct(operand_words x ev (strlit "stack_pop") args 1 p ls rt r z eq_refl Mx Fr Ev Enter Run Flow)as(G & W).
refine(conj G(conj D(conj B _)));intros q Low;apply W;split.
+ apply scratch_frame_slot_disjoint;[exact Fr|lia|lia].
+ pose proof(proj1 Fr)as L;change(scratchStart<=w2n ev)in L;lia. }
assert(Plain:setup_plain x z ev).
{ split;[exact Heap|split].
2:{ destruct Kind as[->| ->].
- exact(slot_above_frame x z (strlit "charge_gas") args p ls rt ev r eq_refl Mx Ev Enter Run).
- destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx) Fn Found)as ->.
exact(pop_above_frame (set_locals ls(dec_clock x)) z ev r Mx Ev Fr Run Flow). }
intros i I.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall j,j<280 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Cls:kept_class ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Ba:bank_apart x ev(ev+n2w i)%w).
{ pose proof(proj1(proj1 Cell))as(_ & _ & _ & b & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _).
intros base c Hb Hc;rewrite B in Hb;rewrite C in Hc;injection Hb as <-;injection Hc as <-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(packet_stack_writer stmt e ev rec (ev+n2w i)%w (gas_cell x ev i) M Fr Gap Cls site f args Check Here x p ls rt r z At (conj(proj1 Cell)(conj Ba eq_refl))Enter Run Flow))). }
exact(conj(conj(regions_operand o x z _ _ _ _ _ Heap Reg)
(packet_stack_writer stmt e ev rec a _ M Fr Gap (proj1 Clear) site f args Check Here x p ls rt r z At Cell Enter Run Flow))
(Move x z Plain Px)).
Qed.

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Theorem checked_setup_special (e y:state 64 F) stmt bnd extra special r:
checked_extra_effects special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Live site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z) ->
preserves_phrase stmt e Live q) ->
Live e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Live T _(checked_function_invocation _ _ Live T bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Live f Rd T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
2:{ exact(Writers site f args(or_intror Ext)Here x p ls rt r0 z At Ix Enter Body Fl). }
clear B;rename Base into B.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
* exact(setup_stack _ e site f args M (or_introl Chg) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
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
* exact(setup_stack _ e site f args M (or_intror Pop) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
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
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(W & Step).
exact(conj W(Move x z Step Px)).
+ exact(Writers site f args (or_introl Wr) Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct(launch_store q)eqn:Store.
2:{ exact(Special q Sp Store T x r0 z At Ix Body Fl). }
clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem checked_setup_watch (e y:state 64 F) stmt bnd extra r:
checked_extra_effects launch_store(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Live site f args) ->
Live e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Check Class M Writers.
refine(checked_setup_special e y stmt bnd extra launch_store r Check Class M Writers _).
intros q Yes No;congruence.
Qed.

Theorem setup_prefix_watch (e y:state 64 F) f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e Live site f args) ->
Live e ->evaluate(started_prefix(function_body f0),e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Kind M Writers.
refine(checked_setup_watch e y _ launch_bnd (fun _=>false) r _ (fun f B=>or_introl B) M _).
- destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)].
- intros site f args[W|Bad] Here;[exact(Writers site f args W Here)|discriminate].
Qed.
End Prefix.
End Qz223a.

Module Qz223b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qz3 Qz2da Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f26 Qz17 Qz971 Qzed6 Qz2ff Qz48b Qz31f Qz461 Qz5 Qz1a2 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).

Lemma setup_state_charge stmt (e:state 64 F) site args:
mapped e ->calls_here site(strlit "charge_state_gas")args ->
preserves_invocation stmt e Live site(strlit "charge_state_gas")args.
Proof.
intros M Here x p ls rt r z At Ix En Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((Reg & Cell) & Px) & Bf & Ga).
pose proof(proj1(proj1(proj1 Cell)))as Ev.
pose proof(charge_inv_light stmt e x ev rec site args M Fr Gap Here x p ls rt r z At
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga)) En Run Flow)as(_ & Buf).
split;[|exact Buf].
pose proof En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & W).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r (proj1 Mx) Ev A K W charge_cw Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
enough(Watch z /\setup_plain x z ev)as(Wz & Step)by exact(conj Wz(Move x z Step Px)).
refine(setup_local o bs tx msg fence first ev rec a Fr Gap x z
(charge_globals(set_locals ls(dec_clock x))z r(proj1 Mx)Run) D B _ _ (conj Reg Cell)).
- pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros q H;apply Keep;intros i I E;subst q.
destruct H as[L|[L|(j & J & Eq)]].
+ rewrite Off in L by(cbn in I;intuition lia);lia.
+ rewrite Off in L by(cbn in I;intuition lia);cbn in I;intuition lia.
+ apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
- apply Keep;intros i I;apply(proj1 Hand);cbn in I|-*;tauto.
Qed.

Definition funds_extra (f:mlstring):=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas").
Theorem funds_prefix_watch (e y:state 64 F) f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e Live site f args) ->
Live e ->evaluate(before_mark funds_mark(function_body f0),e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Kind M Writers.
assert(Check:exists bnd, checked_extra_effects launch_store(effect_function bnd 5)(before_mark funds_mark(function_body f0))=true /\
forall f,bnd f=true ->call_bnd f=true).
{ destruct Kind as[->| ->].
- exists call_bnd;split;[exact call_prefix_checked|auto].
- exists cc_bnd;split;[exact cc_prefix_checked|intros f B;unfold call_bnd;rewrite B;reflexivity]. }
destruct Check as(bnd & Check & Inc).
refine(checked_setup_watch o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ bnd funds_extra r Check _ M _).
- intros f B;apply Inc in B;unfold call_bnd,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;
apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args[Wr|Ext] Here;[exact(Writers site f args(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+ exact(Writers site f args(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+ exact(Writers site f args(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+ apply bool_decide_spec in C;subst f;exact(setup_state_charge _ e site args M Here).
Qed.
End Prefix.
End Qz223b.

Module Qz223c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qz1d6d Qz1bfe Qz1bf6 Qz2da Qz13d6 Qz1b19 Qz46 Qz1b09 Qz1bed Qz13a3 Qz90 Qz1b00 Qz1b10 Qz5 Qz1b14 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.


Import ListNotations.


Lemma packet_scratch_shape {F}(a:state 64 F) root stack ev rec tail l hp:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->
kept_class ev rec x /\handler_outside ev rec x /\operand_untouched ev x /\
w2n rec<=w2n x /\cellP a ev rec x(memory a x).
Proof.
intros N Live Hp LimitHp.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
intros x A High.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X];[lia|].
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(conj Cls(conj Hd(conj _ (conj _ (conj Sx(conj(Ba x Bm)eq_refl)))))).
- split.
+ exact(proj2 Cls 16 ltac:(cbn;tauto)).
+ destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
- destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
Qed.
End Qz223c.

Module Qz223d.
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
Import Qz198 Qzdb Qz95d Qz1 Qz253 Qz254 Qz46 Qze5 Qz7f Qz1245 Qz180 Qz7e Qz50 Qz5 Qz49 Qz96d Qz25a Qz8c.
Open Scope N_scope.
Import extra.
Import panLang.
Local Opaque evaluate guest_table.
Lemma rejected_guard {F}(s:state 64 F) msg w:
has_word s(strlit "msg")msg ->eval s(fst(fst depth_parts))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true ->
exists d,gas_cell s msg 128=panSem.Word d /\1024<=w2n d.
Proof.
intros M E N0.
assert(Nz:w<>n2w 0)by(intros ->;discriminate N0).
change(eval s (Cmp Lower (Const(n2w 1024))(Op Add [depth_field(strlit "msg"); Const(n2w 1)]))=Some(ValWord w))in E.
destruct(Qz1245.lower_true _ _ _ _ E Nz)as(a & b & [= <-] & R & Lt).
change(1024<w2n b)in Lt.
cbn[eval OPT_MMAP]in R.
destruct(eval s(depth_field(strlit "msg")))as[[[d]| |]|]eqn:Read;try discriminate R.
exists d;split;[exact(read_cell_word _ _ _ _ (Qz1.increment_eval s _ _ _ M)Read)|].
change(Some(ValWord(d+(n2w 1+n2w 0))%w)=Some(ValWord b))in R.
injection R as <-;rewrite(proj1 WORD_ADD_0)in Lt.
destruct(N.lt_ge_cases (w2n d) 1024)as[Small|Big];[|lia].
rewrite frame_slot_offset in Lt by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition rejected_depth {F}(s t:state 64 F) ev flag:=
flag=ValWord(n2w 0) /\exists u last msg d,reached begin_generic s reject_branch u /\
evaluate(reject_branch,u)=(Some(panSem.Return flag),last) /\state_frame t=state_frame last /\globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a) /\
gas_cell u ev 112=panSem.Word msg /\gas_cell u msg 128=panSem.Word d /\1024<=w2n d.

Theorem reject_depth {F}(s t:state 64 F) ev empty flag:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
rejected_depth s t ev flag.
Proof.
intros Code Ev Empty Run Nonone.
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
assert(Key:has_word u(strlit "msg")msg)by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(rejected_guard u msg w Key Test On)as(d & ReadD & Limit).
assert(Ey:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
pose proof(read_cell_word _ _ _ _ (gas_address_eval y _ _ 112 Ey)V)as M.
exists u,last,msg,d;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run (fst(fst depth_parts)) reject_branch panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G(conj Foot(conj M(conj ReadD Limit))))]].
Qed.
End Qz223d.

Module Qz223e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6f Qz21c6 Qz2a0 Qz21c4 Qz21c5 Qz223c Qz223d Qz1bf6 Qz47e Qzdb Qz3 Qz2a5 Qz253 Qz1b19 Qzd91 Qz46 Qze5 Qz4d Qz4c Qz2bf Qz1b09 Qz7f Qzdf8 Qz1c39 Qz1c32 Qz1c35 Qz1bed Qz1f24 Qz17 Qz13a3 Qzed4 Qz47f Qz1b00 Qz2ff Qz2e4 Qz7e Qz50 Qz51 Qz2d7 Qz255 Qz5 Qz96d Qz162 Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>copy_watch h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Away:forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w).

Lemma watch_refund (s t:state 64 F):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i refund_frame_fields ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
W s -> W t.
Proof.
intros G D B Keep ((R & X & Apart & Old) & Path).
split.
2:{ refine(refund_trans initial s t Path(refund_memory s t(conj G(conj D(conj B _))))).
intros x Low;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia]. }
split.
- refine(regions_operand h s t _ _ _ _ _ (conj G(conj D(conj B _)))R).
intros x Low;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
- split;[exact(proj1(light_refund_keep s t s ev rec Fr Gap G Keep(conj X(fun _ _=>eq_refl))))|split].
+ assert(K:forall j,List.In j [8;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in *;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
intros b c L8 L232;rewrite K in L8,L232 by(cbn;auto);exact(Apart b c L8 L232).
+ rewrite(Keep a Away);exact Old.
Qed.

Lemma watch_store (s t:state 64 F) dst val:
slot_write refund_frame_fields dst val=true ->W s ->evaluate(panLang.Store dst val,s)=(None,t) ->W t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ s ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(watch_refund s t(proj2(store_keeps_bindings _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(stored_word _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma watch_optional (s t:state 64 F):
mapped s ->W s ->evaluate(refund_if_charged,s)=(None,t) ->W t.
Proof.
intros M Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 3)(refund_if_charged)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(watch_refund s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Free;apply Other;apply Free;cbn[refund_frame_fields List.In];auto 8.
Qed.

Lemma watch_move (s t:state 64 F):state_frame t=state_frame s ->W s ->W t.
Proof.
intros E (C & Path);exact(conj(watch_frame h s t _ _ _ _ _ _ _ _ E C)(refund_trans _ _ _ Path(refund_same _ _ E))).
Qed.

Theorem reject_watch (s t:state 64 F) flag:
mapped s ->W s ->rejected_depth s t ev flag ->W t.
Proof.
intros M W0 (_ & x & last & cm & depth & Site & Run & End & G & K & _).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:W x).
{ apply(watch_refund s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qzdf8.reached_byte_order _ _ _ _ Site)| |exact W0].
intros addr Safe;apply K;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto. }
refine(watch_move last t End _).
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & Final).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Final)as(w & Cond & Push).
pose proof(watch_store x u (gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(watch_store u v (gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A Mx))as Mv.
destruct(watch_optional v w Mv Wv Cond)as(Qw & Path).
split.
2:{ refine(refund_trans initial w last Path _).
exact(refund_stack _ w last ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr
(proj1(proj1(proj2 Qw))) Push Logic.I). }
exact(watch_stack reject_push_tail h w last ev rec 2 _ bs tx msg fence first a reject_push_effect
(mapped_preserved _ _ _ _ Cond Mv) Fr Gap Clear Push Logic.I Qw).
Qed.
Lemma reject_after_call (en mid post fin y:state 64 F) flag value:
mapped en ->W en ->rejected_depth en mid ev flag ->
state_frame post=state_frame mid ->mapped post ->
evaluate(Qz1c39.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->W y.
Proof.
intros M Q Depth Fp Mp Tail Fy.
refine(watch_move fin y Fy _).
destruct(watch_move mid post Fp(reject_watch en mid flag M Q Depth))as(Qp & Path).
split.
2:{ refine(refund_trans initial post fin Path _).
exact(refund_stack _ post fin ev rec 1 _ started_tail_checked Mp Fr (proj1(proj1(proj2 Qp))) Tail Logic.I). }
exact(watch_stack _ h post fin ev rec 1 _ bs tx msg fence first a started_tail_checked Mp Fr Gap Clear Tail Logic.I
Qp).
Qed.
End Rejection.

Lemma reject_watch_seed {F}(s:state 64 F) root stack ev rec tail l hp a:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
owned_packet_cell s ev a ->scratchStart<=w2n a ->
copy_clear ev rec a /\(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) /\
cellP s ev rec a(memory s a).
Proof.
intros N Live Hp Limit Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N Live Hp Limit a Own High)as(C & _ & O & R & P).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(active_cell_shape_hp s ev rec hp a(full_pair s ev rec(proj1(proj1(proj2 Live))))Fe Hp Own)as[X|X];[lia|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Apart:forall i,i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i I D E Eq;apply(f_equal(@w2n 64))in Eq;destruct X as[X|[->| ->]];rewrite !Off in Eq by lia;lia. }
split;[exact(conj C(conj O(conj R(conj(Apart 32 ltac:(lia)ltac:(lia)ltac:(lia))(Apart 40 ltac:(lia)ltac:(lia)ltac:(lia))))))|].
split;[|exact P];intros i I;apply Apart;cbn[refund_frame_fields List.In]in I;intuition lia.
Qed.

Definition rejection_tail {F}(pre y:state 64 F) ev:Prop:=
forall origin bs tx msg fence first rec a,frame_record ev ->w2n rec+104<=w2n ev ->
copy_clear ev rec a ->(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->
copy_watch origin pre bs tx msg fence first ev rec a ->copy_watch origin y bs tx msg fence first ev rec a /\refund_path pre y.

Lemma rejection_tail_sound {F}(h pre en mid post fin y:state 64 F) f ev flag value:
mapped h ->evaluate(started_prefix(function_body f),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
rejected_depth en mid ev flag ->state_frame post=state_frame mid ->mapped post ->
evaluate(Qz1c39.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->rejection_tail pre y ev.
Proof.
intros M Run Eq R Depth Fp Mp Tail Fy o bs tx msg fence first rec a Fr Gap Clear Away (Regions & Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(reject_after_call o pre bs tx msg fence first ev rec a Fr Gap Clear Away en mid post fin y flag value Me _ Depth Fp Mp Tail Fy).
assert(Heap:operand_heap pre en).
2:{ exact(conj(conj(regions_operand o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _ (eq_sym Eq) Cell))(refund_memory pre en Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity.
Qed.
End Qz223e.

Module Qz223f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cc4 Qz21c5 Qzd62 Qz1a85 Qz5.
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

Definition setup_data (x:S):Prop:=
(forall L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition setup_live ev rec a (x:S):=
copy_watch s x bs tx msg fence first ev rec a /\setup_data x.
End Loss.
End Qz223f.

Module Qz2240.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf42 Qzf1e Qz21c2 Qz1cb6 Qz1ef1 Qz21a9 Qz21c5 Qz223f Qz1d6e Qz1918 Qzd62 Qzdb Qz2f5 Qzf95 Qz46 Qze5 Qz113c Qz1bb9 Qzd57 Qz45b Qz17 Qz1c0b Qz1aab Qz31f Qz7e Qz5 Qze5f Qz1d Qz162 Qz1a2 Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.




Lemma setup_expand (start x t o:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec addr ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
setup_live o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x ->
root_driver_memory t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev /\
setup_live o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After (aa & ak & Linked) ((R & Sx & Bank & Cell) & Rows0 & Cache).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 \/ i=168 \/ i=176 ->gas_cell t ev i=gas_cell x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split.
{ exists aa,ak;refine(linked_driver_heap_words x t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked K Dom Be _ _).
- intros loc Bound;apply Low;change(w2n heap_limit)with scratchStart;lia.
- intros;apply B;tauto. }
destruct Clear as(_ & _ & Rx & N32 & N40).
split.
2:{ split.
- intros items Input;pose proof(Rows0 items Input)as Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x t hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items Rows _ _ Before After).
+ constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
* unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
* intros loc End;apply Low;exact(N.le_trans _ _ _ End Max).
+ intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed & Ok).
exact(run_keeps_key key expand_member Closed (expand_body,u) (proj1 M) Ok _ t Body).
- intros ws item kb Input.
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x t K _ Dom Be _ (Cache ws item kb Input)).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (expand_body,u) (proj1 M) eq_refl _ _ Body).
+ intros loc Bound;apply Low;change(w2n heap_limit)with scratchStart;lia. }
split.
- refine(regions_compose o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(owning_heap_frame x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
End Qz2240.

Module Qz2241.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2078 Qz3 Qzf6c Qz1 Qze5 Qz17 Qz971 Qzf87 Qzf88 Qz2076 Qz2ff ReachKey Qz31f Qz7e Qz255 Qz5 Qzf70 Qz2077 Qz2075.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* After the seven operand bindings only the local binding has to survive to
   the first warm site. No invariant on the other setup writers is needed. *)
Lemma setup_masked_argument {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(started_prefix(function_body(launch_fn op)))e site x ->calls_here site(strlit "warm_address")args ->
wmark(masked_operand_name op)site=true ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr (or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here site _ args Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound(wmark(masked_operand_name op))(wax op)(wlf op)wal(masked_operand_name op)(setup_prefix op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)(warm_closed op Op)(setup_prefix op)(warm_check op Op)
z site x(proj1 Mz)(reached_root _ _)I(Kz(cut_scanned op Op))Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
exact(warm_actual_operand x _ _ _ _ _ Mx Key Enter).
Qed.
End Qz2241.

Module Qz2242.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2c8 Qzd95 Qzdf2 Qzdf0 Qz3 Qz2b0 Qz1 Qz253 Qzdf5 Qzdf3 Qz17 Qz482 Qz944 Qz63 Qz259 Qz1c3e Qz2ff Qze7a Qz7e Qz51 Qz19b Qz5 Qz96d Qz1c3a Qzdf1 Qz5f.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.

Lemma throw_launch_writes {F}(s t:state 64 F) (rec:word 64) err:
mapped s ->guest_arenas s ->child_arena s rec ->
evaluate(snd depth_parts,s)=(Some(Exception evm_tag err),t) ->
(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a<scratchStart \/w2n rec<=w2n a ->memory t a=memory s a).
Proof.
intros M Ga Ar Run.
destruct(throwing_prefix_path _ _ _ Qzdf5.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v & last & Path & Here & Bind)].
{ pose proof(read_only_sound _(@mark_readers_sound F)_ child_prefix_is_read_only s t _(proj1 M)Early)as Same.
split;intros;[now rewrite(f_equal snd Same:globals t=globals s)|now rewrite(f_equal fst Same:memory t=memory s)]. }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(read_only_sound _(@mark_readers_sound F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:memory_globals v=memory_globals s)by exact(eq_trans(eq_sym Data)Keep0).

assert(Cv:code v=guest_table)by(rewrite(reached_code _ _ _ _ Here);exact(proj1 M)).
unfold Qzdf5.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
assert(Avoid:@callee_avoids F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(child_entry_arguments x vs p ls rt Look)as(-> & _).
exact(evm_free_sound(function_body guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(finished_bind_to_frame true _ _ _ _(strlit "cm")One(strlit "child_message")binding_actuals launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(child_entry_arguments(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct Ar as(fp & sp & Fp & Sp & Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(child_message_globals(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m & -> & Lo & Hi & Gm).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region & Rlo & Rhi & Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:has_word site(strlit "cm")m)by(unfold site,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=guest_table)by(rewrite(reached_code _ _ _ _ Launch);exact(proj1 M)).
pose proof(launch_tail_throw site fin m err Cs Cm Tail)as Same.
pose proof(eq_trans Exit End)as SF.
assert(Final:memory_globals t=memory_globals mid)by(exact(eq_trans(f_equal (@memory_globals F) SF)Same)).
split.
- intros k Ne;cbn[set_locals dec_clock set_clock globals]in Gm;rewrite(f_equal snd Final:globals t=globals mid),Gm,Gv,FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[contradiction Ne;exact(eq_sym E)|reflexivity].
- destruct Ga as(hp & f & p & (_ & Fp0 & _) & (_ & _ & Low & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
intros a A;rewrite(f_equal fst Final:memory t=memory mid),<-(f_equal fst MGv:memory v=memory s).
apply Outside;unfold outside_allocation;lia.
Qed.
End Qz2242.

Module Qz2243.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c4 Qz21c5 Qz1d6f Qz21c6 Qz223e Qz3 Qz253 Qz254 Qz2b2 Qze5 Qz7f Qzdf8 Qzd8a Qz1c32 Qz1c35 Qz1bed Qz17 Qz944 Qz47f Qz2ff Qz7e Qz50 Qz51 Qz255 Qz5 Qz96d Qz1c3c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>copy_watch h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Away:forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w).


Lemma watch_reject_throw (s t:state 64 F) err:
mapped s ->W s ->evaluate(reject_branch,s)=(Some(Exception evm_tag err),t) ->W t.
Proof.
intros M Wx Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t err(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t err(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
pose proof(watch_store h initial bs tx msg fence first ev rec a Fr Gap Away s u
(gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(watch_store h initial bs tx msg fence first ev rec a Fr Gap Away u v
(gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
destruct(watch_optional h initial bs tx msg fence first ev rec a Fr Gap Away v w Mv Wv Cond)as(Qw & Path).
split.
2:{ refine(refund_trans initial w t Path _).
exact(refund_stack _ w t ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr
(proj1(proj1(proj2 Qw))) Push eq_refl). }
exact(watch_stack reject_push_tail h w t ev rec 2 _ bs tx msg fence first a reject_push_effect
(mapped_preserved _ _ _ _ Cond Mv) Fr Gap Clear Push eq_refl Qw).
Qed.
End Rejection.

Lemma generic_throw_split_prefix {F}(h pre en mid t:state 64 F) f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
active_child en ev ->empty_word en ->
evaluate(begin_generic,en)=(Some(Exception evm_tag err),mid) ->
state_frame t=state_frame mid ->
rejection_tail pre t ev \/
(exists u last,globals u=globals en /\rejection_tail pre u ev /\reached begin_generic en (snd depth_parts) u /\
evaluate(snd depth_parts,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last).
Proof.
intros M Run Eq R Ev (empty & Empty) Throw Exit.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(throwing_call_before_message en mid ev empty err(proj1 Me)Ev Empty Throw)
as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ Me At)as Mu.
assert(Heap:operand_heap pre en).
{ split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity. }
assert(Head:rejection_tail pre u ev).
{ intros o bs tx msg fence first rec a Fr Gap Cls Away (Regions & Cell).
refine(watch_refund o pre bs tx msg fence first ev rec a Fr Gap Away en u Gl _ _ _ _).
- now rewrite(proj2 Me),(proj2 Mu).
- exact(Qzdf8.reached_byte_order _ _ _ _ At).
- intros addr Safe;apply Mem;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto.
- exact(conj(conj(regions_operand o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _ (eq_sym Eq) Cell))(refund_memory pre en Heap)). }
destruct Cases as[->| ->].
- left;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a last t (eq_trans Exit End)
(watch_reject_throw o pre bs tx msg fence first ev rec a Fr Gap Cls Away u last err Mu
(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)Branch)).
- right;exists u,last;exact(conj Gl(conj Head(conj At(conj Branch(eq_trans Exit End))))).
Qed.
End Qz2243.

Module Qz2244.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c6 Qz223e Qz2242 Qz2243 Qzdb Qz3 Qz2b0 Qz46 Qz2b2 Qzd8a Qz1f24 Qz17 Qz944 Qz1aab Qz2ff Qz7e Qz50 Qz51 Qz255 Qz5 Qz96d Qz162 Qz5f.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.

Theorem throw_generic_tail_prefix {F}(h pre en mid t:state 64 F) f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
active_child en ev ->empty_word en ->guest_arenas en ->
evaluate(begin_generic,en)=(Some(Exception evm_tag err),mid) ->
state_frame t=state_frame mid ->rejection_tail pre t ev.
Proof.
intros M Run Eq R Ev Empty Ga Throw Exit.
destruct(generic_throw_split_prefix h pre en mid t f prefix ev err M Run Eq R Ev Empty Throw Exit)
as[Done|(u & last & G & Head & At & Branch & End)];[exact Done|].
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M R) At)as Mu.
assert(Gu:guest_arenas u)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ga).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg & Sx & Bank & Old) & Path).
assert(Ar:child_arena u rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(throw_launch_writes u last rec err Mu Gu Ar Branch)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom & _ & Be & _).
refine(watch_move o pre bs tx msg fence first ev rec a last t End _).
split.
2:{ refine(refund_trans pre u last Path(refund_scratch _ _ _ _ Branch Keys _));intros;apply Words;lia. }
split.
- refine(regions_compose o u last _ _ _ _ _ Reg _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame u last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by discriminate;exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;discriminate|apply Keys;discriminate|exact Dom|exact Be|].
intros loc Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- split;[exact(proj1(light_launch_throw_keep u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch))|split].
+ pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros base cap L8 L232;unfold gas_cell in L8,L232;rewrite Words in L8,L232 by(right;rewrite Off by lia;lia).
exact(Bank base cap L8 L232).
+ rewrite Words;[exact Old|right;exact(proj1(proj2(proj2 Cls)))].
Qed.

Lemma rejection_tail_same {F}(s:state 64 F) ev:rejection_tail s s ev.
Proof. intros o bs tx msg fence first rec a Fr Gap Cls Away Q;exact(conj Q(refund_same s s eq_refl)). Qed.

Theorem throw_generic_tail {F}(h pre en mid t:state 64 F) f ev err:
mapped h ->evaluate(started_prefix(function_body f),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
active_child en ev ->empty_word en ->guest_arenas en ->
evaluate(begin_generic,en)=(Some(Exception evm_tag err),mid) ->
state_frame t=state_frame mid ->rejection_tail pre t ev.
Proof. exact(throw_generic_tail_prefix h pre en mid t f (started_prefix(function_body f)) ev err). Qed.
End Qz2244.

Module Qz2245.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz72 Qz441 Qz3 Qz2f5 Qz437 Qz2f4 Qz119d Qz352 Qz356 Qzd8a Qz22 Qz17 Qz60f Qz62f Qz43c Qz7e Qz51 Qz255 Qz119b Qz5 Qz1d Qz96d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Definition generic_marker(p:prog 64):=match p with
|Dec k _ (Var Global g) (Seq (Call _ f _) _) =>
bool_decide(k=strlit "empty") && bool_decide(g=strlit "evm_empty") && bool_decide(f=strlit "set_retdata")
|_=>false end.

Example generic_observer:generic_marker begin_generic=true.
Proof. reflexivity. Qed.
Example generic_closed:forallb(excluded_entry generic_marker arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example generic_init:forallb(excluded_entry generic_marker init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition extra_pure f:=bool_decide(f=strlit "frame_mem_alloc" \/f=strlit "trap_with").
Example extra_closed:forallb(Qz2f5.entry_ok scratch_key extra_pure)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition launch_seed f:=extra_pure f || ext_scratch_seed f.
Lemma launch_seed_env {F} sp:@credit_env(scratch_value sp) F launch_seed.
Proof.
intros f Q;unfold launch_seed in Q;apply orb_true_iff in Q as[Pure|Ext];[|exact(ext_scratch_seed_env sp f Ext)].
intros vs pc ls sh L s t v M S E.
destruct(FLOOKUP guest_table f)as[[args [b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold scratch_value in *;rewrite(run_keeps_key _ _ extra_closed (_,set_locals ls s)(proj1 M)(lookup_guest_entry _ _ _ _ _ _ extra_closed Decl Pure) _ _ E);exact S.
Qed.

Definition launch_helpers:=ext_scratch_helpers++List.map strlit
["stack_pop";"st_be32";"bswap64";"st_be64";"to_address_masked";"u256_is_zero";"sat_word";"add_sat";"ceil32";"words_of";"mul64x64";"memory_gas_cost";"extend_memory_cost1";"extend_memory_cost2";"htab_has";"is_warm_address";"charge_gas";"warm_address";"ext_code_of";"is_valid_delegation";"calculate_delegation_cost";"calculate_message_call_gas";"frame_mem_alloc";"extend_memory"].
Definition launch_calls:=Eval vm_compute in fold_left add_arena_routine launch_helpers launch_seed.
Definition launch_ok f:=arena_check launch_calls(started_prefix(function_body f)) &&
keeps_key(strlit "ev")leaves_active(started_prefix(function_body f)).
Lemma launch_ok_both:launch_ok guestFn_op_staticcall=true /\launch_ok guestFn_op_delegatecall=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma generic_arenas input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic en ->lower<=clock en ->guest_arenas en.
Proof.
intros D start U P R Time.
refine(paired_source_arena generic_marker start en begin_generic lower generic_closed generic_init
_ _ _ _ _ _ (declaration_base guestAst _ s0 D) U P generic_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
Qed.

Lemma prefix_room {F} f (h pre en:state 64 F) ev (rec:word 64):
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped h ->active_child h ev ->
(exists sp,FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
evaluate(started_prefix(function_body f),h)=(None,pre) ->memory_globals pre=memory_globals en ->
guest_arenas en ->
exists fp sp,active_child en ev /\FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n rec.
Proof.
intros K M Ev (sp & Sp & Side) E Data (hp & f1 & s1 & (_ & Fp1 & Sp1) & (_ & _ & _ & Bound & _)).
assert(Ok:launch_ok f=true)by(destruct K as[->| ->];apply launch_ok_both).
unfold launch_ok in Ok;apply andb_true_iff in Ok as(A & B).
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) launch_helpers launch_seed (launch_seed_env sp))as Env.
assert(Keep:scratch_value sp(globals pre))by exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ A h pre _ M Sp E Logic.I).
change(FLOOKUP(globals pre)(strlit "scratch_ptr")=Some(ValWord sp))in Keep.
rewrite(f_equal snd Data:globals pre=globals en),Sp1 in Keep;injection Keep as <-.
exists f1,s1;split;[|split;[exact Fp1|split;[exact Sp1|lia]]].
unfold active_child;rewrite<-(f_equal snd Data:globals pre=globals en).
exact(eq_trans(run_keeps_key _ _ (proj1 active_writer_table)(started_prefix(function_body f),h)(proj1 M) B _ _ E)Ev).
Qed.
End Qz2245.

Module Qz2246.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz45f Qz2244 Qz223e Qz1c3b Qz1c39 Qz2245 Qz21b6 Qz223d Qz21bd Qz3 Qz1 Qz1bf Qze5 Qzd8a Qz473 Qz2f0 Qz191 Qz17 Qz946 Qz971 Qz90 Qz2ff Qz60f Qz10 Qzf54 Qz1ca0 Qz7e Qz50 Qz51 Qz255 Qz1919 Qz1a3 Qz5 Qz1d Qzc Qz96d Qzf68.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition quiet_loss (start s y:S) op (Fail:S->word 64->Prop):Prop:=
exists h f t,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f /\
(reached Qz1d.entry_call start(function_body f)h /\reached frame_dispatch_call s(function_body f)h) /\
state_frame h=state_frame(dispatch_entry s(n2w op)) /\
((exists exn ev0,active_child s ev0 /\evaluate(function_body f,h)=(Some(Exception(strlit "EvmErr")exn),t) /\
((evaluate(started_prefix(function_body f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t ev0) \/
exists pre en mid,evaluate(started_prefix(function_body f),h)=(None,pre) /\memory_globals pre=memory_globals en /\
reached(function_body f)h begin_generic en /\quiet_generic_arguments en /\
evaluate(begin_generic,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\state_frame t=state_frame mid /\
rejection_tail pre t ev0 /\Fail pre ev0) /\
exists z u,state_frame z=state_frame t /\evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,u) /\state_frame y=state_frame u) \/
(exists value en mid flag,evaluate(function_body f,h)=(Some(panSem.Return value),t) /\
state_frame y=state_frame t /\reached(function_body f)h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\quiet_generic_arguments en /\
(exists ev pre,active_child s ev /\active_child en ev /\rejected_depth en mid ev flag /\
evaluate(started_prefix(function_body f),h)=(None,pre) /\memory_globals pre=memory_globals en /\
rejection_tail pre y ev /\Fail pre ev))).

Lemma quiet_loss_dispatch input ctxt s0 k s u y op j ev rec lower (Fail:S->word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock u ->active_child s ev ->frame_record ev ->w2n (rec:word 64)+104<=w2n ev ->
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
(op=244 \/op=250) ->reached Qz1d.entry_call start frame_dispatch_call s ->mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
source_work statement_steps frame_dispatch_call s=Some j ->state_frame y=state_frame u ->
packet_loss_shape y ->(forall pre,rejection_tail pre y ev ->Fail pre ev) ->
(forall pre t z u exn,rejection_tail pre t ev ->mapped t ->state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->Fail pre ev) ->quiet_loss start s y op Fail.
Proof.
intros D start U P Time Ev Fr Gap Scratch Op Root M Fetch Call W End Bad Loss Caught.
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
assert(B:exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\function_body(opcode_decl op)=function_body f)
by(destruct Op as[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto).
destruct B as(f & Kind & Fb).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(call_handler_return _ s _ z op rv Op Cen Hop DL Run)as(h & t & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(reached_trans _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|right]]]].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f))=fst(started_parts(operand_suffix op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target started_mark [] (function_body f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f)))Qz1c39.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(checked_call_post op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
assert(F:state_frame y=state_frame t)by(rewrite End;exact HEnd).
exists value,en,mid,flag;split;[exact HRun|split;[exact F|split;[exact R|split;[exact E|split;[exact Q|]]]]].
pose proof(reached_trans _ _ _ _ _ _ AtH R)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold active_child;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch) Prefix Data Ga)as(fp & sp & A & Fp & Sp & Bound).
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
exists ev,pre;split;[exact Ev|split;[exact A|]].
assert(Depth:rejected_depth en mid ev flag).
2:{ split;[exact Depth|split;[exact Prefix|split;[exact Data|]]].
pose proof(rejection_tail_sound h pre en mid post fin y f ev flag value Mh Prefix Data R Depth Fp0 Mp Tail(eq_trans F Exit))as Rt;exact(conj Rt(Loss pre Rt)). }
apply(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E).
intro H;pose proof(One H)as Eq;rewrite H in E.
refine(push_no_packet_loss input ctxt s0 k en mid ev rec [] D ReachG
A Ga (ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Bound)))) (conj Fr(conj Gap _)) (or_introl Q) E (packet_loss_data y mid _ Bad)).
+ intros a I;inversion I.
+ exact(f_equal(@memory_globals _)(eq_trans F Eq)).
- destruct(call_handler_exception _ s _ z op exn Op Cen Hop DL Run)as(h & t & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(reached_trans _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|left]]]].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
assert(Lost:forall pre,rejection_tail pre t ev ->Fail pre ev).
{ intros pre Rt;exact(Caught pre t (set_var(strlit "err")exn(set_locals(locals s)z)) u exn Rt
(mapped_preserved _ _ _ _ HRun Mh) HEnd eq_refl Handler End). }
exists exn,ev;split;[exact Ev|split;[exact HRun|split;[|exists z,u;exact(conj HEnd(conj Handler End))]]].
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target started_mark [] (function_body f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f)))Qz1c39.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(checked_throw op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre & en & mid & Prefix & Data & R & Q & E & F)].
+ left;exact(conj Early(Lost t(rejection_tail_same t ev))).
+ right;exists pre,en,mid;refine(conj Prefix(conj Data(conj R(conj Q(conj E(conj F _)))))).
pose proof(reached_trans _ _ _ _ _ _ AtH R)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold active_child;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch) Prefix Data Ga)as(fp & sp & A & _).
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
pose proof(throw_generic_tail h pre en mid t f ev exn Mh Prefix Data R A (ex_intro _ empty Empty) Ga E F)as Rt.
exact(conj Rt(Lost pre Rt)).
Qed.

(* A single prefix argument suffices for both returns and all EvmErr exits. *)
Lemma quiet_loss_setup start s y op Fail:
quiet_loss start s y op Fail ->
exists h f ev pre r,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f /\
(reached Qz1d.entry_call start(function_body f)h /\reached frame_dispatch_call s(function_body f)h) /\
state_frame h=state_frame(dispatch_entry s(n2w op)) /\active_child s ev /\
evaluate(started_prefix(function_body f),h)=(r,pre) /\launch_flow r /\Fail pre ev.
Proof.
intros(h & f & t & Kind & Fn & Hit & Eq & Cases).
destruct Cases as[(exn & ev & E & _ & [(Early & Bad)|(pre & en & mid & Prefix & _ & _ & _ & _ & _ & _ & Bad)] & _)|
(v & en & mid & flag & _ & _ & _ & _ & _ & ev & pre & E & _ & _ & Prefix & _ & _ & Bad)].
- exists h,f,ev,t,(Some(Exception(strlit "EvmErr")exn)).
exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Early(conj eq_refl Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
Qed.
End Qz2246.

Module Qz2247.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qzdb Qz1f52 Qz46 Qze5 Qz1b09 Qz90 Qz1b00 Qz1b90 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.


Import ListNotations.

Lemma packet_headers_preserved {F}(a out:state 64 F) ev rec:
frame_record ev ->full_packet a ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,packet_allocations out ev b len ->packet_allocations a ev b len.
Proof.
intros (Pf & Roof & _) Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply frame_slot_offset;lia).
intros b len [Del|(q & c & P & D & Z & Rest)].
- left;refine(relocated_back_five a out ev tab b len Name _ _ Del).
+ apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
+ intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;unfold gas_cell in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold gas_cell in Slot;rewrite Slot in P;injection P as <-.
assert(Header:forall i,List.In i [0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exists v,c;exact(conj Slot(conj D(conj Z Rest))).
Qed.
End Qz2247.

Module Qz2248.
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
Import Qz21c2 Qz1cc4 Qz21c5 Qz1f53 Qz2247 Qz21b1 Qz21b3 Qz2089 Qz21c6 Qz223e Qz1f41 Qzd62 Qz1b19 Qz1a85 Qz2016 Qz1f52 Qz46 Qze5 Qzd8a Qzd57 Qz1bed Qz13a3 Qz90 Qz1b00 Qz1b90 Qzf0b Qz5 Qz223c Qz2da Qz1c32.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition quiet_prefix_ok:Prop:=
(forall rec a,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
handler_outside ev rec a ->cellP s ev rec a(memory s a) ->copy_watch s pre bs tx msg fence first ev rec a) /\
(forall L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition packet_tail_ok(t:state 64 F):Prop:=
forall rec a,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->handler_outside ev rec a ->
copy_watch s pre bs tx msg fence first ev rec a ->
preserves_regions s t bs tx msg fence first /\memory t a=memory s a /\active_child t ev /\
(forall L,floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma protected_log_step start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_tail_ok t ->quiet_prefix_ok ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((Res & Pack) & Clear & Capacity) Tail (Watch & Preserve & CacheStep).
pose proof(proj1(proj1 X))as(E & R & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x /\active_child t ev /\
(forall L,floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,cache_prefix pre w q k bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(_ & Hand & _).
exact(Tail rec x Fr Gap Cls Away Hand (Watch rec x Fr Gap Cls Hand Cell)). }
assert(Header:owned_packet_cell s ev (ev+n2w 88)%w).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer & _ & Et & Row & CacheEnd).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj1(proj2(Keep x A H))))as Stable.
pose proof(CacheEnd ws item kb (CacheStep ws item kb Prefix))as Ct.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full (fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(Row items (Preserve items Rows)).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
Lemma reject_log_step start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
rejection_tail pre t ev ->quiet_prefix_ok ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Live Head Tail.
refine(protected_log_step start t root stack rec tail l kb Before After N X C Live Head _).
intros r a Fr Gap Cls Away Hand Watch.
destruct(Tail s bs tx msg fence first r a Fr Gap Cls Away Watch)
as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
- intro L;exact(refund_rows pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
- intros ws item key;exact(refund_cache pre t ws item key bs pl rows n bo arr tx log builder msg fence first Path).
Qed.
End Prefix.
End Qz2248.

Module Qz2249.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz464 Qz1be Qz1d6c Qz1d6f Qz1d6d Qzd62 Qz1be5 Qz3 Qz1 Qz1cad Qz46 Qz113c Qz45b Qz1c9a Qzf69 Qz1c15 Qz1b92 Qz17 Qzf6f Qz13a3 Qz1cdd Qz94d Qz11d3 Qz2ff Qz1a6 Qz4fa Qz1a5 Qz100e Qz7e Qz50 Qz51 Qz484 Qz5 Qz1197 Qz4e9 Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Definition operand_cells {F}(s t:state 64 F)ev:=
forall a,operand_untouched ev a ->memory t a=memory s a.

Lemma bal_pop_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last v,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(binding_heap s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:operand_cells s z ev).
{ exact(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{
destruct Entry as(vs & A & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)stack_lookup Look)as Eb;subst bd.
pose proof(pop_exception_memory (set_locals ls(dec_clock s)) z tag ex (proj1 Ms) Body)as Mem.
split;[|split;[split;[intros i I;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]].
2:{ exact(buffer_data_transfer s t ev (eq_trans (f_equal (@memory_globals _)Ft) Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(bal_inv_data o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj (operand_binding_buffer s u key _ [] ev 1 Price Ms Fr (proj1(proj1 LF)) Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_access_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:operand_cells s z ev).
{ refine(reader_invocation body start (fun u=>operand_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma bal_mask_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(binding_heap s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:operand_cells s z ev).
{ exact(proj2(operand_words s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(operand_binding_buffer s u key _ es ev 0 Price Ms Fr (proj1(proj1 LF)) Bind)|];split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Qz2249.

Module Qz224a.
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
Import Qz1cb5 Qz1157 Qz1d6c Qzd62 Qz3 Qz1 Qz1cad Qz1d74 Qz1d75 Qz436 Qz22 Qz1192 Qz1c9a Qz1155 Qz17 Qz946 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz1a3 Qz1198 Qzd6c Qz5 Qz1d6a Qz1d Qz9ec Qz1a2 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem ext_high_record input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(rj_frame ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_high_k input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n heap_limit)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal (@memory 64 _) Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal (@memory 64 _) Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End Qz224a.

Module Qz224b.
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
Import Qz1cb5 Qz1157 Qzed7 Qz1d6c Qz2249 Qz224a Qz1d6d Qz20d2 Qzd62 Qzdff Qzdb Qz3 Qz1 Qz1cad Qze7e Qz13cb Qz1d76 Qz436 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz1bed Qz45f Qz1c9a Qzf23 Qz17 Qz946 Qzdfe Qz13a3 Qz90 Qzed6 Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz51 Qz1a3 Qz5 Qz1d6a Qz1d Qz1b14 Qz9ec Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.




Lemma operand_cell_step {F}(s t:state 64 F)ev rec x v:
frame_record ev ->operand_untouched ev x ->cellP s ev rec x v ->executing_stack_words t ev rec ->
operand_cells s t ev ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _) A(_ & Bank & E) St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
assert(H:forall i,i=8 \/ i=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply W.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia|rewrite Off by lia;lia]. }
intros b c B C;rewrite H in B,C by auto;exact(Bank b c B C).
Qed.

Lemma high_cell_step {F}(s t:state 64 F)ev rec x v:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n x ->cellP s ev rec x v ->executing_stack_words t ev rec ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _) Gap A(_ & Bank & E) St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
intros b c B C;unfold gas_cell in B,C;rewrite W in B,C by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Bank b c B C).
Qed.

Theorem lookup_tail_cell (ext:bool) input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->storage_key_order bs tx) ->
reached Qz1d.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
kept_class ev rec x ->operand_untouched ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_cells _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(operand_cell_step h t ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l1 t ev rec x val0 (f_equal (@memory_globals _) F1)).
pose proof(operand_cell_step h u1 ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 B1)))) K1)as G1.
destruct(bal_mask_step_cells _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(cellP_data l2 l1 ev rec x val0 (f_equal (@memory_globals _) F2)).
pose proof(operand_cell_step u1 u2 ev rec x val0 Fr Unt G1 (proj1(proj1(proj1(proj2 B2)))) K2)as G2.
destruct(bal_access_step_cells _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(operand_cell_step u2 l2 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l3 l2 ev rec x val0 (f_equal (@memory_globals _) F3)).
pose proof(operand_cell_step u2 u3 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 B3)))) K3)as G3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(phrase_cell chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(phrase_cell chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(bal_warm_above u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(high_cell_step u4 u5 ev rec x val0 Fr Gap Rx G4 (proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(bal_warm_cache u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(block_key_address bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(phrase_cell T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
- destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(get_account_high_k input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(phrase_cell T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
Qed.
End Qz224b.

Module Qz224c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qzed7 Qz464 Qz224b Qz1d80 Qz1d7c Qz1d99 Qz1d94 Qz1d86 Qz1cc1 Qz1d87 Qz1cc2 Qz1d95 Qz1ba1 Qz3 Qz2a5 Qz13d6 Qz16f6 Qz1710 Qze5 Qz1cb1 Qz1688 Qz45b Qz1bed Qz1017 Qzf1e Qz17 Qzdfe Qz1bdc Qz944 Qz390 Qz945 Qz31f Qz7e Qz1233 Qz5 Qz100d Qz1b14 Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.


Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Lemma read_cell_high {F}(x z:state 64 F) ev rec a val0:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->cellP x ev rec a val0 ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall loc,w2n rec<=w2n loc ->memory z loc=memory x loc) ->cellP z ev rec a val0.
Proof.
intros Fr Gap High W Keys Words.
exact(high_cell_step x z ev rec a val0 Fr Gap High W
(executing_stack_high_keys x z ev rec Fr Gap Keys Words (proj1 W)) Words).
Qed.

Theorem sload_body_cell {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r watch:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
kept_class ev rec watch ->w2n rec<=w2n watch ->cellP h ev rec watch(memory h watch) ->
cellP t ev rec watch(memory h watch).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good Class High Init.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(_ & _ & Sites).
set(P:=fun x:state 64 F=>cellP x ev rec watch(memory h watch)).
assert(Calls:forall site f args,sload_allowed f=true ->calls_here site f args ->
preserves_lexical_invocation (function_body guestFn_op_sload) h P site f args).
2:{ refine(checked_lexical_exit (function_body guestFn_op_sload) h P
(fun x y H _ _=>cellP_data x y ev rec watch _ H) sload_allowed Calls M sload_checked r t Init Run _).
destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached.
exact(packet_stack_writer _ h ev rec watch _ M Fr Gap Class site f args Stack Here).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(cellP_data x z ev rec watch _ D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(read_cell_high x z ev rec watch _ Fr Gap High W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(read_cell_high x z ev rec watch _ Fr Gap High W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(read_cell_high x z ev rec watch _ Fr Gap High W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros loc Hloc;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body loc (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) Hloc)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites _ _ At))as H.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1 W)))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(read_cell_high x z ev rec watch _ Fr Gap High W).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1 W))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1 W)) H) Body).
Qed.
End Qz224c.

Module Qz224d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd6b Qz2a0 Qz21c2 Qz1eef Qz1ef2 Qz223f Qz224c Qz1d6e Qz1f18 Qz1f16 Qzd62 Qzdb Qz3 Qz1bf9 Qzf6c Qz1 Qzf0f Qz13d6 Qzd91 Qze5 Qzd57 Qz17 Qzded Qz1aa7 Qz2e4 Qz50 Qzeff Qz843 Qzf83 Qz684 Qze51 Qzf0b Qz5 Qz9fd Qzf76 Qz6b0 Qz152 Qzda Qz162 Qze1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.

Import ListNotations.
Section Warm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (o:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(setup_live o bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma setup_warm_address (s t:S) ev rec a addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->mapped s ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s (load_table(memory s)ev 168) addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Live ev rec a s ->Live ev rec a t.
Proof.
intros Fr Gap Above M Setup RelKey Addr Run Before After ((R & Cell) & Rows0 & Cache).
pose proof Setup as(_ & _ & (Ev & _) & _ & r & b & Tables & (floor & Rows) & (A & B)).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp & H & Al & Lim & Pa & Pb & Wa & Wb & Row & _).
assert(S168:gas_cell s ev 168=Word(table_address r))by(rewrite Pa;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address r))by(rewrite Pa,A;apply load_cell_word).
destruct RelKey as(start & Start & Rel).
rewrite <-Pa in Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & OrdEnd & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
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
assert(Ft:state_frame t=state_frame fin)by exact(eq_trans EndFrame Inner).
pose proof(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
split;[split|split].
- refine(regions_compose o s t bs tx msg fence first R _).
intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(owning_state_frame fin t bs tx msg fence first O Ft).
exact(proj1(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv O BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first O eq_refl RO) (or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall)).
- pose proof(proj1(setter_layout_globals en fin hp rv Men H Al Lim SetCall))as Keys.
pose proof(executing_stack_floor s ev rec(proj1 Cell))as Low.
refine(read_cell_high s t ev rec a _ Fr Gap Above Cell _ _).
+ intros k I;rewrite(f_equal globals Ft:globals t=globals fin);apply Keys;cbn in I|-*;tauto.
+ intros loc Bound;rewrite(f_equal memory Ft:memory t=memory fin).
exact(reusable_set_high en fin hp r addr(n2w 1)rv (proj1 RowEn) H Lim Men eq_refl eq_refl eq_refl SetCall loc
ltac:(change(w2n heap_limit)with scratchStart;lia)).
- intros L0 I.
apply(rows_frame_step fin t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After Ft).
exact(warm_set_rows en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 r hp addr (n2w 1) rv Men After
(rows_frame_step s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After eq_refl (Rows0 L0 I))
(or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall).
- intros ws item kb I.
refine(cache_frame_eq fin t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft _).
exact(cache_supported_set en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4) r hp addr(n2w 1)rv
(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl (Cache ws item kb I))
(or_introl eq_refl) S152 RowEn H Al Lim Rel M eq_refl eq_refl eq_refl SetCall).
Qed.
End Warm.
End Qz224d.

Module Qz224e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qzf91 Qz2f4 Qz17 Qz2076 Qz31f Qz7e Qz255 Qz5 Qzf70 Qz2077 Qz2075.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Definition unexpected_warm op q :=
wcall q && negb(wmark(masked_operand_name op)q || wmark(strlit "code_address")q).

Lemma warm_sites_closed op:(op=244 \/op=250) ->
forallb(excluded_entry(unexpected_warm op)wcx)(functions guestAst)=true /\
excludes_site(unexpected_warm op)wcx(started_prefix(function_body(launch_fn op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem remaining_warm_site {F} op(e x:state 64 F)site args:
(op=244 \/op=250) ->mapped e ->
reached(started_prefix(function_body(launch_fn op)))e site x ->calls_here site(strlit "warm_address")args ->
wmark(masked_operand_name op)site=false ->
site=delegated_warm /\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(warm_sites_closed op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as E.
unfold unexpected_warm in E;rewrite(wcall_here _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply wmark_shape in Hit;subst site;destruct Here as(_ & <-);split;reflexivity.
Qed.
End Qz224e.

Module Qz224f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz2241 Qz223c Qz2246 Qz2248 Qz21c6 Qz223e Qz223f Qz2240 Qz21c7 Qz224d Qz223a Qz1f41 Qz224e Qzd62 Qz3 Qz2b0 Qzf6c Qz1 Qz1569 Qzf91 Qz2da Qz13cb Qz1b19 Qz46 Qze5 Qz2bf Qz1d54 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz1bed Qz1f24 Qz1f2a Qzf1e Qzf42 Qz17 Qz13a3 Qz1b00 Qz2ff Qz31f Qz7e Qz50 Qz51 Qz843 Qz255 Qzf83 Qz5 Qz1d Qzf70 Qz1a2 Qz2077 Qzf85 Qz2075 Qz11a6 Qz5f.
Import Qz1bf Qz45f.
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
Definition setup_linked ev x:=Data x /\root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev.
Definition setup_context ev rec a x:=(copy_watch s x bs tx msg fence first ev rec a /\setup_linked ev x) /\placed_frame_buffer x ev /\guest_arenas x.
Definition setup_key (en:S) ev:=exists addr,has_word en(strlit "addr")addr /\
warm_relative_key en(load_table(memory en)ev 168)addr.

Lemma setup_message (x en:S) ev rec:
state_frame en=state_frame x ->guest_arenas x ->executing_stack_words x ev rec ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E Ga Sx Root.
assert(Ar:child_arena x rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
apply(message_setup_same x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)).
refine(conj Ga(conj Ar(conj(proj1 Sx)(conj _ Root)))).
destruct Root as(aa & ak & _ & _ & Links);exact Links.
Qed.

Lemma setup_masked_key (x:S) ev ls:
frame_record ev ->guest_arenas x ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w ->
setup_key (set_locals ls(dec_clock x)) ev.
Proof.
intros(Floor & Roof & _)(hp & fp & top & (Hp & _) & _) Addr.
exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma setup_warm_call (x z:S) ev rec a args p ls rt r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
setup_context ev rec a x ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->setup_context ev rec a z.
Proof.
intros M Fr Gap Clear Before After ((Watch & DataX & Root) & Bf & Ga) Enter Body Fl (addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(proj1(proj2 Watch))as Sx.
pose proof(setup_message x en ev rec eq_refl Ga Sx Root)as Setup.
assert(Supported:supported_warm_entry en ev)by(right;right;exists addr;auto).
destruct(warm_account_setup en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body)
as(Arena & _ & _ & _ & Linked).
assert(I:LiveAt ev rec a en).
{ split;[exact(watch_frame s x en _ _ _ _ _ _ _ _ eq_refl Watch)|].
destruct DataX as(R & C);split.
- intros L Input;exact(refund_rows x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (refund_same x en eq_refl)(R L Input)).
- intros w q k Input;exact(refund_cache x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (refund_same x en eq_refl)(C w q k Input)). }
destruct(setup_warm_address s bs pl rows n bo arr tx log buf address msg fence first lo en z ev rec a addr rv
Fr Gap (proj1(proj2(proj2 Clear))) M Setup Rel Arg Body Before After I)as(W & D).
refine(conj(conj W(conj D Linked))(conj _ Arena)).
exact(warm_account_buffer en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body Bf).
Qed.

Definition setup_failure (start d:S) op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f0 /\
reached Qz1d.entry_call start(function_body f0)h /\reached frame_dispatch_call d(function_body f0)h /\
state_frame h=state_frame s /\
active_child s ev /\frame_record ev /\w2n rec+104<=w2n ev /\
copy_clear ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") /\calls_here site f args /\
reached(started_prefix(function_body f0))h site x /\setup_context ev rec a x /\
Qz7e.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\~setup_context ev rec a z.

Lemma quiet_setup_failure start d op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->state_frame d=state_frame s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
forall h f0 pre r,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
function_body(opcode_decl op)=function_body f0 ->
reached Qz1d.entry_call start(function_body f0)h ->reached frame_dispatch_call d(function_body f0)h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
~quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
setup_failure start d op.
Proof.
intros Before After M0 Buffer Arena M D N X (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
pose proof(proj1(proj1 X))as(Ev & _).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->setup_linked ev x ->setup_linked ev z).
{ intros x z (Heap & Slots & _) (DataX & aa & ak & Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,frame_record ev ->w2n u+104<=w2n ev ->copy_clear ev u a ->
handler_outside ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(setup_context ev u a pre)as((Wa & Da & _) & _)by exact(conj Wa Da).
refine(setup_prefix_watch s bs tx msg fence first ev u a Fr Gap Cls Hand (setup_linked ev) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J & Bf & Ga);split.
- destruct(setup_expand start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(light_extend start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev).
{ intros -> Key;apply Lost.
exact(setup_warm_call x z ev u a args p ls rt v (path_mapped _ _ _ _ Mh Visit) Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0);rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message s h ev rec H Arena (proj1 X) Init) site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct Enter as(vs & _ & Found & _).
destruct Fns as[->|Other].
- assert(Fw:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fw Found)as ->.
exact(warm_address_no_evm (set_locals ls(dec_clock x)) z ex(proj1 Mx)Body).
- rewrite(proj1 Mx)in Found.
exact(priced_callees_quiet _ Other vs p ls rt Found (set_locals ls(dec_clock x)) z ex(proj1 Mx)Body). }
exists f0,h,ev,u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:owned_packet_cell s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(reject_watch_seed s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_ & Hand & _).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.

Lemma quiet_failure start d y op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->state_frame d=state_frame s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
quiet_loss start d y op(fun pre e=>~quiet_prefix_ok s pre e bs pl rows n bo arr tx log buf address msg fence first lo) ->
setup_failure start d op.
Proof.
intros Before After M0 Buffer Arena M D N X Layout Init Loss.
destruct(quiet_loss_setup _ _ _ _ _ Loss)as(h & f0 & e & pre & r & Kind & Fn & (Hit & LocalHit) & Entry & E & Run & Flow & Bad).
assert(H:state_frame h=state_frame s)by(rewrite Entry;exact D).
pose proof(proj1(proj1 X))as(Ev & _).
unfold active_child in E;rewrite(f_equal globals D:globals d=globals s)in E.
assert(e=ev)by(unfold active_child in Ev;rewrite Ev in E;now injection E);subst e.
exact(quiet_setup_failure start d op ev root stack rec tail l kb Before After M0 Buffer Arena M D N X Layout Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad).
Qed.
End Loss.
End Qz224f.

Module Qz2250.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz1f42 Qzdb Qze58 Qz3 Qz1 Qz46 Qz17 Qzefa Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qzf76 Qz6b0 Qz162 Qz1175 Qzd66 Qz1173 Qz889 Qze55.
Import Qze51 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Lemma paid_warm_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->remaining_links s tx ->gas_cell s msg 152=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
transaction_fields_after_record t tx /\remaining_links t tx.
Proof.
intros Tables Order (St & Cr) Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(gas_cell s msg 152=Word(table_address r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L & Le & End).
unfold gas_cell;apply(W _ _ _ L Le End (proj1(apart_as_segments _ _)Away _ _ Own)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(reusable_set_high s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Member (cap & q & P & Slot & Row).
unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(p & actual & z & Eq & ((_ & Sc) & _ & _)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:table_address r<>table_address q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh))(map table_address siblings)(table_address r) ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(proj2 Group r q Ir (in_or_app _ _ _(or_introl Iq)) Ne)b len Seg)C).
}
split;[refine(Keep _ _ St)|refine(Keep _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.
End Qz2250.

Module Qz2251.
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
Import Qz1156 Qz11d9 Qz2a0 Qz21c1 Qz2250 Qz1f42 Qzd62 Qzdb Qz3 Qz1 Qzf0f Qzd91 Qze5 Qz183 Qz1155 Qzf42 Qz11da Qz17 Qzded Qz2e4 Qz7e Qz115a Qzf17 Qz50 Qz51 Qz843 Qz684 Qzd6c Qz5 Qz9ec Qz6b0 Qz152 Qzda Qz1175 Qz1a2 Qz1173 Qz11de Qz11bb.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Lemma remaining_frame {F}(s t:state 64 F)tx:state_frame t=state_frame s ->
remaining_links s tx ->remaining_links t tx.
Proof.
intros E (A & B);split;[eapply linked_transaction_field_data;[| | |exact A]|eapply linked_transaction_field_data;[| | |exact B]];
first[exact(f_equal (@memory_globals F)E)|exact(f_equal (@memaddrs 64 F)E)|exact(f_equal (@be 64 F)E)].
Qed.

Lemma paid_tables_warm {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->has_word s(strlit "addr")addr ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
paid_tables bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros builder M Ev (D & Slot) Field0 (((Rs & Cache & Idx) & Order) & Floor & Links) Addr Rt Run.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tables:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:gas_cell en msg 152=Word tab)by exact Field0.
unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
pose proof(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first (block_key_address bs) warm_fields (Build_record_table 152 20 24 4) tab addr (n2w 1) rv Tables (linked_cache_frame s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl) eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first tab addr (n2w 1) rv Tables(read_indexes_state_frame s en _ _ eq_refl Idx) Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(warm_set_keeps_handle_order en fin bs pl rows n bo arr tx log builder msg fence first tab addr (n2w 1) rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
destruct(paid_warm_fields en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv
Tables Floor (remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32 & High & FloorF & LinksF).
split;[unfold gas_cell;rewrite(f_equal memory FrT:memory t=memory fin);exact Msg32|].
split;[intros a A;rewrite(f_equal memory FrT:memory t=memory fin);exact(High a A)|].
split.
- split.
+ exact(conj Rt(conj(linked_cache_frame fin t _ _ Cf(f_equal (@globals 64 F)FrT)(f_equal (@memaddrs 64 F)FrT)(f_equal (@be 64 F)FrT)(f_equal (@memory 64 F)FrT))(read_indexes_state_frame fin t _ _ FrT Ifin))).
+ exact(handles_data fin t bs msg(f_equal (@memory_globals _)FrT) Ofin).
- split;[apply(transaction_field_floor_frame fin t tx FloorF)|exact(remaining_frame fin t tx FrT LinksF)].
intros;unfold gas_cell;now rewrite(f_equal memory FrT:memory t=memory fin).
Qed.


Lemma paid_warm_call {F}(x z:state 64 F) ev args p ls rt rv bs pl rows n bo arr tx log buf msg fence first addr:
let builder:=BuilderKeyBuffer buf in
mapped x ->frame_record ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
root_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first x ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->
gas_cell z msg 32=gas_cell x msg 32 /\
(forall a,scratchStart<=w2n a ->memory z a=memory x a) /\
paid_tables bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros builder M Fr Ev (aa & ak & _ & _ & E & _) (aa' & ak' & Rt & _)
(Ix & Floor & Links) (vs & _ & Look & _) Body Arg.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
refine(paid_tables_warm en z ev (load_table(memory x)ev 168)addr rv bs pl rows n bo arr tx log buf msg fence first
M Ev _ _ _ Arg Rt Body).
- split;[apply(scalar_frame_access x ev 168 M Fr);[lia|reflexivity]|exact(load_cell_word x ev 168)].
- rewrite E;exact(load_cell_word x msg 152).
- exact(conj(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(conj Floor (remaining_frame x en tx eq_refl Links))).
Qed.
End Qz2251.

Module Qz2252.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz224e Qz1ca3 Qz2078 Qz3 Qzf6c Qz1 Qzf91 Qz2f4 Qze5 Qz248 Qz473 Qz17 Qz971 Qzf87 Qzf88 Qz2076 Qz2ff ReachKey Qz31f Qz7e Qz5 Qzf70 Qz2075.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Definition funds_setup op:=before_mark funds_mark(function_body(opcode_decl op)).
Definition funds_rest op:=before_mark funds_mark(operand_suffix op).
Definition warm_alias (op:N):N:=if op=?242 then 244 else 250.
Lemma funds_scan op:(op=241 \/op=242) ->
nsuffix 8(funds_setup op)=Some(funds_rest op) /\
donly wcall wcx 8(funds_setup op)=true /\
scanned_to(masked_operand_name op)8(funds_setup op)false=true /\
rrk_check(wmark(masked_operand_name op))(wax(warm_alias op))(fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true /\
excludes_site(unexpected_warm op)wcx(funds_setup op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma funds_masked_argument {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
wmark(masked_operand_name op)site=true ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(funds_scan op Op)as(Cut & Only & Scan & Check & _).
assert(Closed:forallb(excluded_entry(wmark(masked_operand_name op))(wax(warm_alias op)))(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(warm_closed 250(or_intror eq_refl))|exact(warm_closed 244(or_introl eq_refl))]. }
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here site _ args Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound(wmark(masked_operand_name op))(wax(warm_alias op))(fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)Closed(funds_rest op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
exact(warm_actual_operand x _ _ _ _ _ Mx Key Enter).
Qed.

Theorem funds_other_warm {F} op(e x:state 64 F)site args:
(op=241 \/op=242) ->mapped e ->
reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
wmark(masked_operand_name op)site=false ->
site=delegated_warm /\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(funds_scan op Op)as(_ & _ & _ & _ & Scan).
assert(Closed:forallb(excluded_entry(unexpected_warm op)wcx)(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(proj1(warm_sites_closed 250(or_intror eq_refl)))|exact(proj1(warm_sites_closed 244(or_introl eq_refl)))]. }
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as E.
unfold unexpected_warm in E;rewrite(wcall_here _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply wmark_shape in Hit;subst site;destruct Here as(_ & <-);split;reflexivity.
Qed.
End Qz2252.

Module Qz2253.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz1d6c Qz21c2 Qz21c4 Qz1ef0 Qz1f1b Qz1ef2 Qz1cc4 Qz2221 Qz218b Qz2186 Qz2235 Qz1d6e Qzd62 Qz3 Qz1 Qz13ce Qz1d75 Qz436 Qz1a85 Qz22 Qz1170 Qz116d Qzd57 Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qzf17 Qz50 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2.
Import Qz51 Qz2237 Qz2239 Qz1175 Qz1f42.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem setup_lookup_frames input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
executing_stack_state ex ev rec ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
(transaction_fields_after_record ex tx ->remaining_links ex tx ->paid_fields ex ef tx msg) /\
preserves_regions ex ef bs tx msg fence first /\
(forall floor kbuf address lo items,
floored_rows ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
floored_rows ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items) /\
(forall ws row kb,witness_cache_after_workspaces start ws ->
cache_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(heap_account_read_frame true ex en tx target eq_refl A)(heap_block_read_frame ex en bs target eq_refl B)). }
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
assert(Finish:state_frame ef=state_frame z2)by(rewrite Ft1,Ft2,Final;reflexivity).
split.
{ intros Fields Links.
destruct(account_paid_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen)
as(_ & Paid).
destruct(paid_fields_data ex ex en tx msg (conj eq_refl(conj Fields Links)) eq_refl eq_refl eq_refl)as(_ & Oe & Le).
destruct(paid_fields_data en z en2 tx msg (Paid Oe Le) eq_refl eq_refl eq_refl)as(W & O2 & L2').
destruct(get_code_paid en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2
(proj1 Order) Gap After Me2 Sk Body2 O2 L2')as(V & Rest).
exact(paid_fields_data ex z2 ef tx msg(conj(eq_trans V W)Rest)
(f_equal (@memory_globals HostMemory.HostMemory)Finish)(f_equal (@memaddrs 64 _)Finish)(f_equal (@be 64 _)Finish)). }
split.
- apply(regions_frame ex z2 ef bs tx msg fence first Finish).
pose proof(proj1(account_region_frame input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)
(executing_stack_data ex en ev rec eq_refl Prefix) RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:preserves_regions ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(regions_compose ex en z _ _ _ _ _ (regions_frame ex ex en _ _ _ _ _ eq_refl R0) CacheZ)as PostZ.
pose proof(get_code_regions en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(regions_compose ex en2 z2 _ _ _ _ _ (regions_frame ex z en2 _ _ _ _ _ eq_refl PostZ) Keep)as Cache2.
exact Cache2.
- split.
+ intros floor kbuf address lo items Rows.
apply(rows_frame_step z2 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Finish).
pose proof(get_account_rows input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge Before After target Kp Kb Kaddr
(rows_frame_step ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows))as CacheZ.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2 (rows_frame_step z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
exact Cache2.
+ intros ws row kb Work Cache.
apply(cache_frame_eq z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Finish).
assert(Get:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)en).
{ eapply Qz1a3.reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(get_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr
(cache_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache))as CacheZ.
pose proof(get_code_cache en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2 (cache_frame_eq z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
exact Cache2.
Qed.
End Qz2253.

Module Qz2254.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz21c5 Qz21b1 Qz224f Qz2253 Qz224c Qz1f41 Qzd62 Qz3 Qz2f5 Qz1 Qz13d6 Qz119e Qz119d Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1d2e Qz1d33 Qz1d Qz9ec.
Import Qz2237 Qz1f42 Qz1175 Qzf61.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem lookup_setup_context input ctxt s0 k sys ex ef v lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=setup_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
let Ix:=fun x=>lookup_handles x bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
C ex ->Ix ex ->evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
C ef /\Ix ef /\above_active_frame ex ef ev /\
(transaction_fields_after_record ex tx ->remaining_links ex tx ->paid_fields ex ef tx msg).
Proof.
intros D start main builder C Ix Sys Visit U P Time Sponge Gap After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & (Rows & Cache) & Links) & Bf & Ga) (Idx & Handles) Run.
pose proof(setup_message bs pl rows n bo arr tx log buf msg fence first ex ex ev rec eq_refl Ga (proj1 Cell) Links)as Setup.
destruct(reached_initialized_ext_setup input ctxt s0 k sys sys ex ef target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Visit U P Time Sponge Idx Order Addr Mode Fr Fr (N.le_refl _) Setup Handles Run)
as((Gf & _ & _ & _ & Lf) & Hf & B).
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
pose proof Idx as(RM & Code & Read).
destruct(setup_lookup_frames input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P ltac:(lia) Sponge Gap After (proj1 Cell) RM Code Read Order Addr Mode Run)as(Paid & R & F & K).
split.
2:{ split.
- exact(conj(initialized_lookup_indexes input ctxt s0 k sys ex ef lower target v bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Time Sponge Idx Order Addr Mode Run)Hf).
- split;[|exact Paid].
pose proof(proj1(proj2(proj1 Cell)))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(executing_stack_floor ex ev rec(proj1 Cell))as Low.
intros q Bound;exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia) ltac:(lia) Run). }
split;[|exact(conj(B Bf)Gf)].
split.
- split;[exact(regions_compose o ex ef _ _ _ _ _ Reg R)|].
pose proof(proj1(proj2(proj1 Cell)))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(executing_stack_floor ex ev rec(proj1 Cell))as Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Sys Visit))as M.
refine(read_cell_high ex ef ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ _).
+ intros key In;destruct(classic(key=strlit "scratch_ptr"))as[->|Ne].
* rewrite Sp;exact(ext_returns_scratch ex ef top v M Sp Run).
* assert(I:List.In key live_keys)by(cbn in In|-*;intuition congruence).
pose proof((proj1(forallb_forall _ _))ext_live_keys key I)as Checks.
apply andb_true_iff in Checks as[Closed Check];exact(run_keeps_key _ _ Closed (_,ex)(proj1 M)Check _ _ Run).
+ intros q Bound;exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia) ltac:(lia) Run).
- split;[|exact Lf];split.
+ intros L I;exact(F _ _ _ _ _ (Rows L I)).
+ intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(K _ _ _ Work (Cache _ _ _ I)).
Qed.
End Qz2254.

Module Qz2255.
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
Import Qzf8c Qz464 Qz2a0 Qz1 Qzf8d Qz159 Qz17 Qz63 Qz2ff Qz7e Qz50 Qz51 Qz5 Qz162 Qzde9 Qz249 Qz5f Qz4b.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table guestAst.

Definition fresh_step {F}(x y:state 64 F):=
exists hp stop,table_heap_frame x y hp stop /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
(forall q,scratchStart<=w2n q ->memory y q=memory x q).

Lemma copy_twenty_step {F}(s t:state 64 F)name src rest ret:
mapped s ->guest_arenas s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,fresh_step s u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Live Run;pose proof Live as(hp & fp & top & (Ptr & _) & Ord).
pose proof Ord as(_ & Ceiling & _ & _ & _ & Al & _).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(returning_sequence (copy_twenty name src) rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
exists u,last;split.
2:{ split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]. }
exists hp,stop;split.
- constructor.
+ exact Ptr.
+ exact S.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ exact(eq_trans D2 D1).
+ exact(eq_trans B2 B1).
+ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- split;[exact Keys|].
intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem).
Qed.

(* Once the nested code lookup has returned the only possible mutation
   is allocation of a fresh copy of the delegated address. *)
Lemma price_suffix {F}(s t:state 64 F) ret (P:state 64 F->Prop):
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->guest_arenas x) ->(forall x y,fresh_step x y ->P x ->P y) ->
(forall b ls rt val z,Qz7e.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) p Check x y r (proj1 Mx) E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(Keep mid y Ec D B (Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard).
- pose proof(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard)as Pa.
assert(Ma:mapped after)by exact(mapped_preserved _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(copy_twenty_step after fin (strlit "da")cost_src cost_query ret Ma (Arena _ Pa) Decision)
as(u & out & Step & R & Q & Eq).
apply(Same out fin Eq);exact(Read cost_query u out _ (path_mapped _ _ _ _ Ma R) (Fresh _ _ Step Pa) (proj2(proj2 delegation_readers)) Q).
Qed.
End Qz2255.

Module Qz2256.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c2 Qz1cba Qz21c5 Qz2255 Qz224f Qz224c Qz1d6e Qzd62 Qz3 Qzf91 Qzf8d Qz2da Qz13d6 Qz46 Qze5 Qzf8a Qzd8a Qz473 Qzd57 Qz1bed Qz11fa Qz17 Qz1aab Qz2ff Qz31f Qz7e Qz50 Qz51 Qz255 Qz5 Qz67b Qz1d Qz1197 Qz162 Qz1a2.
Import Qz1bf.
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

Local Abbreviation C:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma setup_fresh ev rec a (x y:S):
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fresh_step x y ->C ev rec a x ->C ev rec a y.
Proof.
intros Fr Gap Clear Before After (hp & stop & Frame & Keys & Hi) (((Regions & Cell) & (Rows & Cache) & Links) & Bf & Ga).
pose proof(setup_message bs pl rows n bo arr tx log buf msg fence first x x ev rec eq_refl Ga (proj1 Cell) Links)as Setup.
destruct(fresh_heap_setup x y ev rec ev bs pl rows n bo arr tx log builder msg fence first hp stop Fr Fr Frame Keys Hi Setup)
as(Gy & _ & _ & _ & Ly).
split.
2:{ split;[|exact Gy];apply(buffer_fields_transfer x y ev);[apply Keys;discriminate| |exact Bf].
intros i I;apply Hi;pose proof Fr as(Floor & Roof & _).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in I.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ refine(regions_compose s x y _ _ _ _ _ Regions _).
intros owns O;exists owns;split;[exact(owning_heap_frame x y _ _ _ _ _ _ _ _ O Frame)|auto].
+ pose proof(executing_stack_floor x ev rec(proj1 Cell))as Low.
refine(read_cell_high x y ev rec a _ Fr Gap (proj1(proj2(proj2 Clear))) Cell _ _).
* intros k I;apply Keys;cbn in I;intuition congruence.
* intros;apply Hi;lia.
- split;[|exact Ly];split.
+ intros L I;refine(rows_heap_step x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Rows L I)Frame _ Before After).
intros k [<-|[<-|[<-|[]]]];apply Keys;discriminate.
+ intros ws item kb I;pose proof(Cache ws item kb I)as C0.
destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof C0 as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
* exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) (Keys (strlit "ws") ltac:(discriminate)) D B _).
intros base len q R W;apply Keep.
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
* split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds (Keys (strlit "bs") ltac:(discriminate)) (Keys (strlit "ts") ltac:(discriminate)) D B _).
intros q Read;apply Keep;exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Read).
Qed.
Lemma setup_read ev rec a:
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->C ev rec a u ->C ev rec a v.
Proof.
intros Fr Gap Cls Before After.
intros u v E D B I;apply(setup_fresh ev rec a u v Fr Gap Cls Before After);[|exact I].
pose proof(proj2(proj2 I))as(hp & fp & sp & (H & _) & _ & Max & _ & _ & _ & Al & _).
pose proof(f_equal fst E:memory v=memory u)as Mem.
pose proof(f_equal snd E:globals v=globals u)as G.
exists hp,hp;split.
- constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|intros;now rewrite Mem].
- split;intros;[now rewrite G|now rewrite Mem].
Qed.

Lemma setup_pricing ev rec a (x y:S) ret:
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped x ->evaluate(cost_program,x)=(Some(panSem.Return ret),y) ->
(forall b ls rt val z,Qz7e.entry_call x(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->C ev rec a z) ->C ev rec a y.
Proof.
intros Fr Gap Cls Before After M Body Code.
refine(price_suffix x y ret (C ev rec a) M Body _ (fun u I=>proj2(proj2 I))
(fun u v=>setup_fresh ev rec a u v Fr Gap Cls Before After) Code).
exact(setup_read ev rec a Fr Gap Cls Before After).
Qed.
Definition setup_leaf_failure (start d:S) op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f0 /\
reached Qz1d.entry_call start(function_body f0)h /\reached frame_dispatch_call d(function_body f0)h /\
state_frame h=state_frame s /\
active_child s ev /\frame_record ev /\w2n rec+104<=w2n ev /\
copy_clear ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\calls_here site f args /\
reached(started_prefix(function_body f0))h site x /\C ev rec a x /\
Qz7e.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\~C ev rec a z.

Theorem reduce_price start d op:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
setup_failure s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->
setup_leaf_failure start d op.
Proof.
intros M Before After (f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of")by tauto.
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite E;exact M).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(started_prefix(function_body f0))h cost_program en).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
apply NNPP;intro None0;apply Lost.
refine(setup_pricing ev rec a en z val Fr Gap Clear Before After Mx Run _).
intros b l ty v y Ent Body;apply NNPP;intro Bad;apply None0.
assert(AtEn:C ev rec a en)by exact(setup_read ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live).
exists f0,h,ev,rec,a,cost_program,(strlit "ext_code_of"),[Var Local(strlit "addr")],en,b,l,ty,v,y.
assert(W:strlit "ext_code_of"=strlit "warm_address" \/strlit "ext_code_of"=strlit "ext_code_of")by(now right).
assert(Call:calls_here cost_program(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
assert(NK:strlit "ext_code_of"=strlit "warm_address" ->~setup_key (set_locals l(dec_clock en)) ev)by discriminate.
assert(NS:strlit "ext_code_of"=strlit "warm_address" ->cost_program=delegated_warm /\([Var Local(strlit "addr")]:list(exp 64))=[Var Local(strlit "code_address")])by discriminate.
repeat first[assumption|split].
Qed.
End Loss.
End Qz2256.

Module Qz2257.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qz3 Qz2da Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f26 Qz17 Qz971 Qzed6 Qz2ff Qz48b Qz31f Qz461 Qz5 Qz1a2 Qz5f.
Import Qz464 Qz181b Qz2252 Qz2f4 Qz2075 Qz431 Qz7e Qz51 Qz473.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Definition sender_site(q:prog 64):bool:=
match q with
|DecCall k _ f _ _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "get_account")
|_=>false end.
Definition sender_bad:=Eval vm_compute in grow_bad sender_site [] 20.
Definition sender_clear f:=negb(member_name sender_bad f).
Example sender_closed:forallb(excluded_entry sender_site sender_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition sender_special(q:prog 64):bool:=
launch_store q ||match q with
|DecCall _ _ _ _ tail=>if sender_site q then arithmetic_read_only(arithmetic_reader 12)tail else false
|_=>false end.
Definition no_getter f:=call_bnd f &&negb(bool_decide(f=strlit "get_account")).

Lemma sender_check op:(op=241 \/op=242) ->
checked_binding_spine sender_site sender_clear(funds_setup op)=true /\
checked_extra_effects sender_special(effect_function no_getter 5)(funds_setup op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End Qz2257.

Module Qz2258.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qz3 Qz2da Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f26 Qz17 Qz971 Qzed6 Qz2ff Qz48b Qz31f Qz461 Qz5 Qz1a2 Qz5f.
Import Qz464 Qz181b Qz2252 Qz2f4 Qz2075 Qz431 Qz7e Qz51 Qz473.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Import Qz2257.
Lemma sender_leaf {F} root (start:state 64 F) (P:state 64 F->Prop) q:
mapped start ->sender_special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z) ->
(forall args,sender_site q=true ->calls_here q(strlit "get_account")args ->
preserves_invocation root start P q(strlit "get_account")args) ->
preserves_phrase root start P q.
Proof.
intros M Special No Same Writer.
unfold sender_special in Special;rewrite No in Special;cbn[orb]in Special.
destruct q;try discriminate Special.
lazymatch goal with |-preserves_phrase _ _ _ (DecCall ?k ?sh ?f ?args ?p)=>
destruct(sender_site(DecCall k sh f args p))eqn:Site in Special;[|discriminate];
pose proof Site as Check;cbn[sender_site]in Check;apply andb_true_iff in Check as[_ Eq];apply bool_decide_spec in Eq;subst f;
pose proof(Writer args Site (conj eq_refl eq_refl))as Fn
end.
intros st0 r t0 At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock st0=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
lazymatch type of A with extra.OPT_MMAP _ ?args=_=>
assert(Enter:Qz7e.entry_call st0(strlit "get_account")args b ls rt)by(exists vs;auto) end.
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
lazymatch type of E with context[evaluate(?p,?st)]=>set(en:=st) in E;destruct(evaluate(p,en))as[o z]eqn:Tail in E end.
injection E as <- <-.
pose proof(mapped_preserved _ _ _ _ B (path_mapped _ _ _ _ M At))as Mu.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Special en z o (proj1 Mu) Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
apply(Same u);assumption.
- injection E as <- <-;exact(Same u (empty_locals u) eq_refl eq_refl eq_refl (Fn _ _ _ _ _ _ At Live Enter B Flow)).
Qed.
End Qz2258.

Module Qz2259.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qz3 Qz2da Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f26 Qz17 Qz971 Qzed6 Qz2ff Qz48b Qz31f Qz461 Qz5 Qz1a2 Qz5f.
Import Qz223b Qz2257 Qz2258.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).


Theorem sender_prefix_watch (e y:state 64 F) f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))e Live site f args) ->
Live e ->evaluate(before_mark funds_mark(function_body f0),e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(checked_setup_special o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ no_getter extra sender_special r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold no_getter in B;apply andb_true_iff in B as[B Ne].
unfold call_bnd,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext] Here.
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here).
- intros q Sp No T;refine(sender_leaf _ e Live q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Qz2259.

Module Qz225a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz223b Qz223c Qz21c1 Qz21c6 Qz223e Qz223f Qz2240 Qz224f Qz21c7 Qz1f41 Qzd62 Qz1ca3 Qz3 Qz1569 Qz2da Qz1b19 Qz46 Qze5 Qz2bf Qz248 Qz113c Qzd57 Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qz13a3 Qz944 Qz1b00 Qz2ff Qz31f Qz7e Qz50 Qz51 Qz5 Qz1d Qz5f.
Import Qzdb Qz21c8 Qz2248 Qz2251 Qz2252 Qz473 Qzf91 Qz2075 Qzf70.
Import Qz1a2 Qz1a3 Qz60f Qz1 Qz1192 Qzdfe Qz2254 Qz2256 Qz436 Qz22 Qz11da Qz9ec Qz2237.
Import Qz2257 Qz2259.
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
Definition paid_context ev u a (x:S):=
(copy_watch s x bs tx msg fence first ev u a /\(Links ev x /\Tables x /\target_cells s x ev msg)) /\placed_frame_buffer x ev /\guest_arenas x.

Definition lookup_arg (en:S):Prop:=
exists target,has_word en(strlit "addr")target /\lookup_key en bs tx target.

Definition paid_lookup_safe (h:S) f0 ev:Prop:=
forall u a site args x p ls rt val z,
frame_record ev ->w2n u+104<=w2n ev ->copy_clear ev u a ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
paid_context ev u a x ->Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
lookup_arg(set_locals ls(dec_clock x)) ->paid_context ev u a z.

Lemma paid_lookup input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
paid_lookup_safe h f0 ev.
Proof.
intros D start main Sys Handler U P Time Sponge KeyGap After Order Layout
rec a site args x p ls rt val z Fr Gap Clear Here At
((Wa & Lx & (Idx & O & L) & Saved) & Bf & Ga) Enter Run (target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(lookup_setup_context input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode
(setup_read s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl
(conj(conj Wa Lx)(conj Bf Ga)))
(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Idx eq_refl eq_refl eq_refl) Run)
as(((Wz & Lz) & Bg) & Iz & High & Paid).
destruct(Paid O (remaining_frame x en tx eq_refl L))as(Low & Rest).
exact(conj(conj Wz(conj Lz(conj(conj Iz Rest)(target_trans s x z ev msg Saved(conj Low High)))))Bg).
Qed.

Definition paid_failure (h:S) f0 ev:Prop:=
exists u a site f args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive") /\calls_here site f args /\
reached(before_mark funds_mark(function_body f0))h site x /\paid_context ev u a x /\
Qz7e.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->~lookup_arg(set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\
~paid_context ev u a z.

Lemma paid_loss start h pre f0 r ev root stack rec tail l kb:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
reached Qz1d.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe h f0 ev ->Tables s ->~(Tables pre /\ target_cells s pre ev msg /\ quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
paid_failure h f0 ev.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M N X (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) Init Safe Seed Bad.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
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
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,frame_record ev ->w2n u+104<=w2n ev ->copy_clear ev u a ->
handler_outside ev u a ->cellP s ev u a(memory s a) ->paid_context ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
refine(sender_prefix_watch s bs tx msg fence first ev u a Fr Gap Cls Hand (fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
- destruct(setup_expand start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev u site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
apply NNPP;intro Lost;apply None0.
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
assert(Cold:f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev).
{ intros -> Key;apply Lost.
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev u a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia. }
assert(Site:f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists op,(op=241 \/op=242) /\opcode_decl op=f0).
{ destruct Kind as[->| ->];[exists 241;split;[now left|reflexivity]|exists 242;split;[now right|reflexivity]]. }
destruct Handler as(op & Op & Fn);rewrite <-Fn in Visit.
refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena (proj1 X) Init) site x args p ls rt Visit Here Mk Enter). }
assert(Ext:f=strlit "ext_code_of" ->~lookup_arg(set_locals ls(dec_clock x))).
{ intros -> Arg;apply Lost;exact(Safe u a site args x p ls rt val z Fr Gap Cls Here Visit I0 Enter Body Arg). }
exists u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:owned_packet_cell s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(reject_watch_seed s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_ & Hand & _).
destruct(Every rec _ Fr Gap Cls Hand Cell)as((_ & (DataPre & _) & Tx & Saved) & _).
refine(conj Tx(conj Saved(conj _ DataPre))).
intros u a Fr0 Gap1 Cls0 Hand0 Cell0;exact(proj1(proj1(Every u a Fr0 Gap1 Cls0 Hand0 Cell0))).
Qed.
End Loss.
End Qz225a.

Module Qz225b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1cce Qz21c2 Qz1ef0 Qz21c5 Qz2186 Qz21b1 Qz2239 Qz21c8 Qz225a Qz224c Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz46 Qze5 Qz1cb4 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1d6a Qz1d Qz1197 Qz162.
Import Qzd63 Qzd6b Qze58 Qzd66 Qzefa Qz116a Qz9fd Qz889 Qz6b5 Qz6b0 Qz183 Qzc30 Qze1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem paid_getter input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga) Run.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup en bs tx target Read Mode)as(Kp & Kb).
destruct(account_read_post input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia) Run)as(Iz & Lz).
destruct(account_region_frame input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T (proj1 Cell) RM Sponge target Kp Kb Addr)as(R & High).
destruct(proj2(account_paid_effect input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
pose proof(get_account_frame_keys en z _ (proj1 M)Run)as Keys.
pose proof(get_account_returns_scratch en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(regions_compose o en z _ _ _ _ _ Reg R)|].
refine(read_cell_high en z ev rec a _ Fr Fit (proj1(proj2(proj2 Clear))) Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(target_trans o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
* intros L I;exact(get_account_rows input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(get_account_cache input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(get_account_heap_grows en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.

Lemma paid_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->lookup_key s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
End Qz225b.

Module Qz225c.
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
Import Qz1cb5 Qz1d6c Qz222e Qz21e4 Qz222f Qz2226 Qz2234 Qz2235 Qz225b Qz21c8 Qz109f Qz319 Qz3 Qz1 Qz17f9 Qz436 Qz46 Qz1ebf Qz1192 Qz17 Qz18 Qzdfe Qz13a3 Qz2ff Qz60f Qz1686 Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Definition first_getter:=Eval cbv [Qz18.site destruct_alive] in Qz18.site [nested] destruct_alive.

Theorem destruct_before_getter input ctxt initial k (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
target_location o ev msg bs ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site f args ->List.In f (List.tl(List.tl destruct_writers)) ->lower<=clock x ->
exists z key,mapped z /\lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
has_word z(strlit "beneficiary")(ev+n2w 240)%w /\has_word z(strlit "originator")key /\
separated_block_account_key bs key /\reached opcode h first_getter z /\lreach first_getter z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(destruct_origin h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f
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
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(lookup_indexes_data u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(conj _ (conj _ (conj Key(conj PathZ Later))))).
- exact(has_word_set_other y u (strlit "alive") (strlit "beneficiary") v _ ltac:(discriminate) Addr).
- exact(has_word_set_other y u (strlit "alive") (strlit "originator") v _ ltac:(discriminate) Orig).
Qed.

Lemma destruct_getter_result input ctxt initial k (x z:S) key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot site x ->calls_here site(strlit "get_account")[Var Local(strlit "originator")] ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped x ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
has_word x(strlit "originator")key ->separated_block_account_key bs key ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
Qz7e.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\heap_in_range z /\call_records x z tx msg.
Proof.
intros D boot Visit Here U P M I Orig Key Floor Order En Call Time.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Orig;rewrite Orig in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(lookup_indexes_data x c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:lookup_key c bs tx key).
{ destruct Key as[Low|Hi];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R & Cache & Ix).
split;[exact(getter_cache_key input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order eq_refl Mode Call)|].
destruct(key_facts_of_lookup c bs tx key Ix Mode)as(Tx & Bl).
destruct(account_records_effect input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx Bl eq_refl R)as(Post & Records).
split;[|exact(call_records_trans x c z tx msg (call_records_frame x c tx msg eq_refl)Records)].
destruct Post as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End Qz225c.

Module Qz225d.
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
Import Qz464 Qz1d6c Qz21e4 Qz10cd Qz2226 Qz225c Qz2233 Qz1d6f Qz21c8 Qz12de Qz2149 Qz101c Qz319 Qz3 Qz2f5 Qz1 Qz10c6 Qz352 Qz16f1 Qz17f9 Qz436 Qz1bf Qze5 Qz2bf Qz115b Qzd8a Qz1ebf Qz1192 Qz12dd Qz1c2b Qz17 Qz18 Qzdfe Qz13a3 Qz2ff Qz60f Qz1686 Qz1e9f Qz31f Qz7e Qz1187 Qz50 Qz51 Qz1684 Qz1a3 Qzdea Qz5 Qz100d Qz1d Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Definition before_second:=Eval cbv [Qz18.site first_getter] in Qz18.site [nested] first_getter.
Definition second_branch(p:prog 64):=match p with
|Seq (Call _ f _) _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition second_calls f:=arithmetic_reader 8 f ||
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f.
Definition second_phrase:=Eval vm_compute in match first_mark_before_call second_branch (strlit "get_account")
before_second with Some p=>p|None=>Skip end.
Local Example second_checked:contextual_prefix_check (fun _=>false) second_branch second_calls before_second=true.
Proof. vm_compute;reflexivity. Qed.

Lemma indexes_operand {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
operand_heap x z ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (G & D & B & W)(R & C & I).
pose proof R as(hp & _ & _ & _ & H & A & Cap & BT & TF & FM & MF & FH & _).
assert(Hz:heap_ptr_at z hp)by(unfold heap_ptr_at;now rewrite G).
assert(Keep:forall p,w2n p+8<=w2n hp ->memory z p=memory x p)by(intros p E;apply W;exact(N.le_trans _ _ _ E Cap)).
split;[exact(runtime_message_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R H Hz A (conj(N.le_refl _)Cap)
ltac:(now rewrite G) ltac:(now rewrite G) D B Keep)|].
split;[exact(linked_cache_older_words x z hp hp tx _ C H Hz(N.le_refl _) ltac:(lia) D B Keep)|].
exact(read_indexes_block_words x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H Hz
(N.le_refl _) D B(fun p _=>Keep p)).
Qed.

Lemma second_getter_site (y x:S)ev bs pl rows n bo arr tx log builder msg fence first key site args:
mapped y ->frame_record ev ->active_child y ev ->
lookup_indexes y bs pl rows n bo arr tx log builder msg fence first ->
has_word y(strlit "originator")key ->lreach before_second y site x ->calls_here site(strlit "get_account")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
has_word x(strlit "originator")key /\args=[Var Local(strlit "originator")].
Proof.
intros M Fr Ev I Orig At Here.
set(P:=fun u:S=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,state_frame t=state_frame s ->P s ->P t).
{ intros s t E Is;exact(lookup_indexes_data s t _ _ _ _ _ _ _ _ _ _ _ _ Is
(f_equal (@memory_globals _)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)). }
assert(K:keeps_key(strlit "ev")leaves_active before_second=true)by(vm_compute;reflexivity).
assert(Calls:lexical_frame_calls before_second y P second_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Hit))as Mu.
apply(Move z (state_frame z) eq_refl).
refine(indexes_operand u z _ _ _ _ _ _ _ _ _ _ _ _ _ (Move (state_frame u) u eq_refl Pre)).
apply orb_true_iff in Name as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u)) z _ (proj1 Mu) Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) K Hit))Ev)as Eu.
exact(sstore_frame_call u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(first_mark_run second_branch (strlit "get_account") before_second
second_phrase y x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ y P (fun _=>false) second_branch second_calls _ _ _ _ (proj1 M)
ltac:(intros p Bad;discriminate) Calls Prefix second_checked (lr0 _ _) (Move y (state_frame y) eq_refl I))as Ready.
assert(Keep:has_word x(strlit "originator")key).
{ unfold has_word;rewrite(lreach_lkeep (strlit "originator") before_second y site x ltac:(vm_compute;reflexivity) At);exact Orig. }
unfold second_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(Qz1e9f.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
split;[exact(Move (state_frame mid) mid eq_refl Ready)|exact(conj Keep(eq_sym(proj2 Here)))].
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Theorem destruct_getter_inputs input ctxt initial k (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
target_location o ev msg bs ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
exists key,separated_block_account_key bs key /\
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
has_word x(strlit "originator")key /\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock z<=clock x-1)in T;lia. }
destruct(destruct_before_getter input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here (or_introl eq_refl) Tx)as(y & key & My & I & Addr & Orig & Key & Path & Next).
assert(Ready:lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
has_word x(strlit "originator")key /\args=[Var Local(strlit "originator")]).
{ unfold first_getter in Next,Path.
apply lreach_deccall_inv in Next;destruct Next as[[-> ->]|(p & l0 & ret & val & u & E & Run & Sh & Shape & Later)].
- exact(conj I(conj Orig(eq_sym(proj2 Here)))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in *.
assert(Rw:reached opcode h before_second w).
{ exact(reached_child _ _ _ _ _ _ Path(lchild_child _ _ _ _ (l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(reached_clock _ _ _ _ (lreach_reached _ _ _ _ Later)))).
pose proof(proj1(destruct_getter_result input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first
_ p l0 ret val D (reached_trans _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl) U P My I Orig Key Floor Order E Run Tu))as Iu.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Ev:active_child w ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
exact(second_getter_site w x ev bs pl rows n bo arr tx log builder msg fence first key site args
(path_mapped _ _ _ _ M Rw) Fr Ev (lookup_indexes_data u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(has_word_set_other y u (strlit "oa")(strlit "originator")val _ ltac:(discriminate) Orig) Later Here). }
exists key;exact(conj Key Ready).
Qed.

Theorem destruct_getter_sites input ctxt initial k (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
target_location o ev msg bs ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\heap_in_range z /\call_records x z tx msg.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Where:reached Qz1d.entry_call boot site x)by(exact(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ At))).
destruct(destruct_getter_inputs input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Time)as(key & Key & Ix & Ax & ->).
exact(destruct_getter_result input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D Where Here U P (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Ix Ax Key Floor Order En Call Time).
Qed.

Theorem destruct_after_getters input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
target_location s ev msg bs ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.map strlit ["move_ether";"emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Writers Run.
refine(destruct_after_alive input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(destruct_getter_sites input ctxt initial k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P (path_mapped _ _ _ _ M Hit) Eq
(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order At Here En Call Bound)as(_ & Range & Records).
exact(conj Range(call_records_trans s x z tx msg Rx Records)).
Qed.
End Qz225d.

Module Qz225e.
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
Import Qz464 Qz10cd Qz2226 Qz225d Qz1d6f Qz12de Qz2149 Qz3 Qz10c6 Qz352 Qz16f1 Qze5 Qz2bf Qzd8a Qz1176 Qz12dd Qz1c2b Qz17 Qz2ff Qz1e9f Qz31f Qz7e Qz50 Qz51 Qz1684 Qz5 Qz1181 Qz100d Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Definition move_mark(p:prog 64):=match p with
|Seq (Call _ f _) _=>bool_decide(f=strlit "move_ether")
|_=>false end.
Definition prior_writers:=List.map strlit ["warm_address";"is_account_alive";"get_account"].
Definition prior_calls f:=second_calls f || bool_decide(f=strlit "to_address_masked") || member_name prior_writers f.
Definition move_phrase:=Eval vm_compute in match first_mark_before_call move_mark (strlit "move_ether")
opcode with Some p=>p|None=>Skip end.
Local Example move_checked:contextual_prefix_check (fun _=>false) move_mark prior_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.

Lemma transfer_operand (x z:S)bs pl rows n bo arr tx log builder msg fence first:
operand_heap x z ->indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (G & D & B & W)(R & I & Floor & Links).
pose proof R as(hp & _ & _ & _ & H & A & Cap & _).
refine(indexed_table_heap_frame x z bs pl rows n bo arr tx log builder msg fence first hp hp R I Floor Links _).
constructor;try assumption;try now rewrite G.
- unfold heap_ptr_at;now rewrite G.
- split;[apply N.le_refl|exact Cap].
- intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
Qed.

Lemma transfer_before_move (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args:
mapped h ->active_child h ev ->frame_record ev ->
indexed_transfer_tables h bs pl rows n bo arr tx log builder msg fence first ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->calls_here q f argv ->
List.In f prior_writers ->Qz7e.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first) ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr I Writers At Here.
set(P:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,state_frame t=state_frame s ->P s ->P t).
{ intros s t E;exact(indexed_transfer_tables_same_data s t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)). }
assert(Calls:lexical_frame_calls opcode h P prior_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active Hit))Ev)as Eu.
apply(Move z (state_frame z) eq_refl).
pose proof(Move (state_frame u) u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H (member_name_in _ _ W) En Run Pu). }
refine(transfer_operand u z _ _ _ _ _ _ _ _ _ _ _ _ _ Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(binding_heap u ev (strlit "to_address_masked") argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u)) z _ (proj1 Mu) Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(sstore_frame_call u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(first_mark_run move_mark (strlit "move_ether") opcode
move_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) move_mark prior_calls _ _ _ _ (proj1 M)
ltac:(intros p Bad;discriminate) Calls Prefix move_checked (lr0 _ _) (Move h (state_frame h) eq_refl I))as Ready.
unfold move_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(Qz1e9f.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(Move (state_frame mid) mid eq_refl Ready).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End Qz225e.

Module Qz225f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz464 Qz1be Qz225d Qz3 Qz16f5 Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz1688 Qz1ca7 Qz17 Qzdef Qz48b Qz7e Qz5 Qz1a8 Qz1a2.
Open Scope N_scope.
Import Parameters.
Import lemmas.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma header_operand {F}(x z:state 64 F) ev f args p ls rt v a:
mapped x ->frame_record ev ->active_child x ev ->
(second_calls f || bool_decide(f=strlit "to_address_masked"))=true ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w) ->memory z a=memory x a.
Proof.
intros M Fr Ev Name En Run Place.
pose proof(proj1 M)as C.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Far:forall i,i<=280 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i Bound Diff D136 Eq;destruct Place as[Low|[->| ->]].
- rewrite Eq,Off in Low by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
apply orb_true_iff in Name as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
pose proof En as(vs & A & L & _).
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as Eb;subst p.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev _ C Ev Roof Run)as(_ & Mem).
apply Mem;left;destruct Place as[Low|[->| ->]];try rewrite Off by lia;lia. }
apply orb_true_iff in Std as[Read|Gas].
{ destruct En as(vs & _ & Lk & _);rewrite C in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x)) z _ C Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x). }
assert(Slots:forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn in I;intuition lia. }
assert(Regular:member_name mark_slot_helpers f=true ->memory z a=memory x a).
{ intro CheckName;set(en:=set_locals ls(dec_clock x))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof En as(vs & A & L & _);rewrite C in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt CheckName L)as Check.
assert(Away:forall i,List.In i mark_safe_slots ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn[mark_safe_slots List.In]in I;intuition lia. }
pose proof(frame_slots_separate p en ev _ _ a C Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en a C Safe (p,en)(reached_root _ _) (Qz2b8.checked_callee _ _ _ _ _ _ C En) _ z Run). }
apply member_name_in in Gas;cbn[List.map List.In]in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.pop_lookup)as ->.
destruct(active_frame_read x ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame (set_locals ls(dec_clock x)) z ev sp v Ev Sp Run)as(_ & _ & Words).
apply Words;apply Far;lia.
- exact(Regular eq_refl).
- exact(Regular eq_refl).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En credit_lookup)as ->.
destruct credit_writes_checked as(A & G & W).
exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ _ C Ev A G W credit_cw Run a Slots).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1ca7.charge_lookup)as ->.
destruct state_charge_writes_checked as(A & G & W).
exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ _ C Ev A G W charge_cw Run a Slots).
Qed.
End Qz225f.

Module Qz2260.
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
Import Qz464 Qz10cd Qz2226 Qz225d Qz225e Qz1d6f Qz12de Qz2149 Qz3 Qz10c6 Qz352 Qz16f1 Qze5 Qz2bf Qzd8a Qz12dd Qz1c2b Qz17 Qz2ff Qz1e9f Qz31f Qz7e Qz50 Qz1684 Qz5 Qz100d.
Import Qz225f Qz191.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).


Definition emit_mark(p:prog 64):=match p with
|Seq (If _ (Call _ f _) _) _=>bool_decide(f=strlit "emit_transfer_log")
|_=>false end.
Definition emit_writers:=strlit "move_ether"::prior_writers.
Definition emit_calls f:=second_calls f || bool_decide(f=strlit "to_address_masked") || member_name emit_writers f.
Definition emit_phrase:=Eval vm_compute in match first_mark_before_call emit_mark (strlit "emit_transfer_log")
opcode with Some p=>p|None=>Skip end.
Local Example emit_checked:contextual_prefix_check (fun _=>false) emit_mark emit_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem before_destruct_emit (h x:S) ev (P:S->Prop):
mapped h ->active_child h ev ->frame_record ev ->P h ->
(forall s t:S,state_frame t=state_frame s ->P s ->P t) ->
(forall s t:S,operand_heap s t ->(forall a,w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w ->memory t a=memory s a) ->P s ->P t) ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->calls_here q f argv ->
List.In f emit_writers ->Qz7e.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->
caller_path emit_mark emit_phrase x opcode h ->P x.
Proof.
intros M Ev Fr I Move Operand Writers Prefix.
assert(Calls:lexical_frame_calls opcode h P emit_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active Hit))Ev)as Eu.
apply(Move z (state_frame z) eq_refl).
pose proof(Move (state_frame u) u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H (member_name_in _ _ W) En Run Pu). }
refine(Operand u z _ (fun a=>header_operand u z ev f argv p ls rt v a Mu Fr Eu Other En Run) Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(binding_heap u ev (strlit "to_address_masked") argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u)) z _ (proj1 Mu) Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(sstore_frame_call u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) emit_mark emit_calls _ _ _ _ (proj1 M)
ltac:(intros p Bad;discriminate) Calls Prefix emit_checked (lr0 _ _) (Move h (state_frame h) eq_refl I))as Ready.
exact(Move (state_frame x) x eq_refl Ready).
Qed.

Lemma emit_site_branch (h x:S) site args:
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
caller_path emit_mark emit_phrase x opcode h.
Proof.
intros At Here.
destruct(first_mark_run emit_mark (strlit "emit_transfer_log") opcode
emit_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold emit_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]];[contradiction| |].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply lreach_if_inv in Branch;destruct Branch as[[-> _]|(flag & _ & Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(Qz1e9f.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact Prefix.
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End Qz2260.

Module Qz2261.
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
Import Qz464 Qz10cd Qz2260 Qz12de Qz3 Qz10c6 Qz16f1 Qz12dd Qz191 Qz17 Qz2ff Qz1e9f Qz31f Qz7e Qz50 Qz51 Qz1684 Qz5 Qz100d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).


Definition deletion_mark(p:prog 64):=match p with
|Seq (If _ (Call _ f _) _) _=>bool_decide(f=strlit "htab_set")
|_=>false end.
Definition deletion_calls f:=arithmetic_reader 8 f || bool_decide(f=strlit "emit_transfer_log").
Definition deletion_phrase:=Eval vm_compute in match first_mark_before_call deletion_mark (strlit "htab_set")
emit_phrase with Some p=>p|None=>Skip end.
Local Example deletion_checked:contextual_prefix_check (fun _=>false) deletion_mark deletion_calls emit_phrase=true.
Proof. vm_compute;reflexivity. Qed.

Theorem before_deletion (h x:S) site args (P:S->Prop):
mapped h ->
(forall s t:S,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall mid,caller_path emit_mark emit_phrase mid opcode h ->P mid) ->
(forall q u argv p ls rt z v,lreach opcode h q u ->calls_here q(strlit "emit_transfer_log")argv ->
Qz7e.entry_call u(strlit "emit_transfer_log")argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->P x.
Proof.
intros M Move Prefix Emit At Here.
assert(Calls:lexical_frame_calls opcode h P deletion_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
apply(Move z (state_frame z) eq_refl eq_refl eq_refl).
pose proof(Move (state_frame u) u eq_refl eq_refl eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Read|Log].
2:{ apply bool_decide_spec in Log;subst f;exact(Emit q u argv p ls rt z v Hit H En Run Pu). }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Hit))as Mu.
destruct En as(vs & _ & Lk & _);rewrite(proj1 Mu)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u)) z _ (proj1 Mu) Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Move u z Eq D B Pu). }
destruct(first_mark_run emit_mark (strlit "htab_set") opcode emit_phrase h x site args eq_refl At Here)as(mid & Cut & Tail).
destruct(first_mark_run deletion_mark (strlit "htab_set") emit_phrase deletion_phrase mid x site args eq_refl Tail Here)as(last & Path & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) deletion_mark deletion_calls _ _ _ _ (proj1 M)
ltac:(intros p Bad;discriminate) Calls Path deletion_checked (caller_path_lexical _ _ _ _ _ Cut)
(Move mid (state_frame mid) eq_refl eq_refl eq_refl (Prefix mid Cut)))as Ready.
unfold deletion_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]];[contradiction| |].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply lreach_if_inv in Branch;destruct Branch as[[-> _]|(flag & _ & Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(Qz1e9f.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact(Move (state_frame last) last eq_refl eq_refl eq_refl Ready).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End Qz2261.

Module Qz2262.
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
Import Qz221a Qz21e8 Qzdb Qz1aec Qz1ab6 Qz1ac6 Qz16f4 Qz1b90 Qz1b0a Qz1ab4 Qz162 Qz4b.
Open Scope N_scope.


(* The frame owns the complete span from keys through order after growth.
   Old transaction rows avoid this span, and any relocated row starts
   beyond the heap pointer at which the span was already live. *)
Lemma deletion_record_clear {F}(s:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a:
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->gas_cell s ev 136=Word tab ->
scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
w2n a+8<=scratchStart ->
(record_word s tx msg a \/w2n hp<=w2n a) ->
deletion_arrays_clear s tab stride a.
Proof.
intros(owns & Rt & Res) Ptr Pub (Lo & ON & NK & KT & _) R Low Case keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold seg_apart;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(heap_fold s hp top Ptr Pt)as Id;subst top.
assert(Seg:relocated_segment s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _ (conj eq_refl _))))))));lia. }
destruct(Res ev rec (or_introl eq_refl) _ _ Seg)as(Own & Above).
assert(Outside:w2n a+8<=w2n keys' \/w2n ord'+(cap'+1)*8<=w2n a).
{ destruct Case as[Old|Fresh];[|right;lia].
destruct(reserved_record_word s bs tx msg fence first owns keys' _ Rt Own Above a Old);[left|right];lia. }
unfold seg_apart;repeat split;lia.
Qed.
End Qz2262.

Module Qz2263.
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
Import Qz21e4 Qz221e Qz2262 Qz21e8 Qz1af6 Qz319 Qzdb Qz3 Qz1 Qz1aef Qz4b Qz1ab6 Qz1ac6 Qz16f4 Qz46 Qz17 Qz1b90 Qz5 Qz1ab4 Qz657 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem deletion_set_records {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret:
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
gas_cell s ev 136=Word tab ->scratch_table_order tab ok on oo ev stride oc ->
deletion_ready s tab ok on oo oc size stride ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,bounded_deletion_cell s tab a ->memory x a=memory s a) ->
mapped x ->heap_in_range x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
heap_in_range t /\call_records x t tx msg /\
(forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros Res H Msg Tx Pub Order R Step Dom Keep M (h & P & Lo & Max & A) T K V Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold x h z P Z)as Id;subst z.
assert(Rx:deletion_ready x tab ok on oo oc size stride).
{ apply(bounded_deletion_frame s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q & Q & Bound & _);pose proof(heap_fold s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(setter_keeps_frontier (w2n h)x t _ M (ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(setter_keeps_heap_alignment x t _ M (ex_intro _ h(conj P A))Run Logic.I)as(q & Q & Al);rewrite Pt in Q;injection Q as <-.
split;[exists top;exact(conj Pt(conj(N.le_trans _ _ _ Lo More)(conj Cap Al)))|].
split.
2:{ intros a High.
apply(deletion_step_keep x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- change(w2n heap_limit)with scratchStart;destruct Order as(Floor & O & N & Kt & Tab);lia.
- destruct Order as(Floor & O & N & Kt & Tab);unfold table_apart,seg_apart;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(records_from_words x t tx msg h top P Pt More D Byte).
intros a W.
assert(Bound:w2n a+8<=w2n h)by(apply(record_word_bound x tx msg h P);[lia|lia|exact W]).
apply(deletion_step_low x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->gas_cell x tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;left.
pose proof Order as(_ & _ & _ & _ & Room);pose proof(w2n_lt ev).
rewrite frame_slot_offset by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
refine(deletion_record_clear s ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R (N.le_trans _ _ _ Bound Max) _ keys nodes ord cap A1 A2 A3 A4 Small).
destruct(Cover a W)as[Old|Fresh];[now left|right;lia].
Qed.
End Qz2263.

Module Qz2264.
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
Import Qz21e4 Qz221e Qz2263 Qz2226 Qz101c Qz319 Qzdb Qz3 Qz1afd Qz352 Qze5 Qz1b09 Qzd8a Qz1c2b Qz17 Qz654 Qz2ff Qz2e4 Qz31f Qz7e Qz1b90 Qz5 Qz100d Qz152 Qzda Qz162 Qz1a2.
Open Scope N_scope.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Opaque evaluate guest_table guestAst.

Example deletion_arguments:allcalls(strlit "htab_set")opcode=
[[frame_slot 136;Var Local(strlit "originator");panLang.Const(n2w 1)]].
Proof. vm_compute;reflexivity. Qed.

Theorem deletion_call_records {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret:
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
heap_in_range t /\call_records x t tx msg /\
(forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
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
destruct(deletion_set_records s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key (Word val) ret
Res H Msg Tx Pub Order R Sy Dom (fun a D=>Keep tab Pub a (or_intror(or_intror D))) Mu Heap T K V Run)as(Post & KeepR & High).
exact(conj Post(conj(call_records_trans x y t tx msg (call_records_frame x y tx msg eq_refl) KeepR)High)).
Qed.
End Qz2264.

Module Qz2265.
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
Import Qz464 Qz3 Qz1 Qz436 Qz22 Qz1ebf Qz17 Qz946 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.

Theorem alive_transfer_effect input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,separated_block_account_key bs key ->
has_word en(strlit "addr")key ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Sep Addr RM.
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
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(indexed_transfer_tables_same_data en x bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl RM)as Tables.
pose proof(returning_initialized_indexed_optional input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first key
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P ltac:(lia) Tables Sponge eq_refl Sep B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(indexed_transfer_tables_same_data y);assumption.
Qed.
End Qz2265.

Module Qz2266.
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
Import Qzd6b Qz2231 Qzdb Qz3 Qz1 Qz46 Qze5 Qzd8a Qz11fa Qz17 Qz115a Qz50 Qz51 Qzefa Qzefd Qz1a52 Qzdea Qzd6c Qz5 Qz67b Qz1181 Qz9fd Qz6b0 Qz162 Qz1175 Qzd66 Qz889 Qze55.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* A warm-set insertion can grow the heap. Recover the post-state heap
   witness from the runtime group while keeping all transaction links. *)
Lemma warm_transfer_set {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In item warm ->
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "t")(table_address item) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
read_indexes t bs tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body Reads (_ & _ & Floor & Links).
assert(In:List.In item((old++fresh)++warm)).
{ apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_segment en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)(proj2(proj1 Group item In)) b len Ob) Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Exit,<-Entry;exact D).
assert(Byte:be t=be s)by(change(be(state_frame t)=be(state_frame s));rewrite Exit,<-Entry;exact B).
assert(Slots:forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec Kind;assert(Small:record_offset spec<=64)by
(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];cbn;lia).
unfold gas_cell;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Post(conj Reads(conj(transaction_field_floor_frame s t tx Floor Slots)_))).
intros spec Member;destruct(Links spec Member)as(h & r & Ph & Slot & Tr).
assert(PeerKeep:forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Seg Cell.
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
assert(Ne:table_address item<>table_address q).
{ intro E;apply(nodup_app_distinct (old++fresh) warm q item ND (in_or_app _ _ _ (or_intror Iq)) Where);symmetry;exact E. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
}
destruct Post as(top & old' & fresh' & warm' & Stop & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx' & _ & Group' & _).
pose proof(truncate_row_segments s t h r Tr Dom Byte PeerKeep)as New.
destruct(row_binding_member _ _ _ _ spec Tx' Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old'++fresh')++warm'))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite (Slots spec Member),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group' q I))as Ready.
pose proof(reusable_address_unique t h top r q (proj1 New) Ready Same)as Id;subst q.
exists top,r;split;[exact Stop|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 New)))].
Qed.

Lemma warm_transfer {F}(s t:state 64 F) ev r addr ret bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
read_indexes t bs tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Act S168 S152 Addr E Post Reads Tables.
destruct(warm_address_event s t ev r addr ret Fr M Act S168 Addr E)
as[Frame|(entry & fin & rv & Start & End & T & K & V & SetCall)].
- exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)Tables).
- destruct(proj1 Tables)as(hp & old & fresh & warm & Lay).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(gas_cell s msg 152=Word(table_address item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(warm_transfer_set s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ rv
Lay Post _ M Start End T K V SetCall Reads Tables).
rewrite Eq;apply in_elt.
Qed.
End Qz2266.

Module Qz2267.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz2233 Qz2266 Qzdb Qz3 Qz1 Qz436 Qzd91 Qz17 Qz13a3 Qz7e Qz1a70 Qz5 Qz1181 Qz9fd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Lemma destruct_warm_transfer {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:
mapped x ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
w2n sponge_frontier<=w2n bs ->
has_word x(strlit "beneficiary")(ev+n2w 240)%w ->
Qz7e.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")] body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Bx Floor Addr En Run Tables.
destruct(destruct_warm_entry x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z
Mx Bx Floor Addr En Run)as(_ & _ & (Post & _ & Reads) & _).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct Bx as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime x bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell x ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell x msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
refine(warm_transfer y z ev a (ev+n2w 240)%w v bs pl rows n bo arr tx log builder msg fence first
Fr Mx Act S168 S152 eq_refl Run Post Reads _).
exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
Qed.
End Qz2267.

Module Qz2268.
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
Import Qz1cb5 Qz109f Qz3 Qz1 Qz436 Qz1176 Qz1ebf Qz17 Qz946 Qz60f Qz31f Qz7e Qz51 Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S := (state 64 HostMemory).
Lemma destruct_getter_transfer input ctxt initial k (x z:S) key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot site x ->calls_here site(strlit "get_account")[Var Local(strlit "originator")] ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped x ->indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
has_word x(strlit "originator")key ->separated_block_account_key bs key ->
w2n sponge_frontier<=w2n bs ->
Qz7e.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D boot Visit Here U P M I Orig Key Floor En Call Time.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Orig;rewrite Orig in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
set(R:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first).
refine(returning_account_frame_k input ctxt initial k (function_body guestFn_get_account) c c z v R D Into
(reached_root _ _)(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl I)
_ _ _ _ Call).
- intros u w Frame;exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals HostMemory)Frame)(f_equal (@memaddrs 64 HostMemory)Frame)(f_equal (@be 64 HostMemory)Frame)).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Tables & Indexes & Ord & Links).
exact(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Ord Links).
- intros en last rv At Fr Ad A Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(returning_initialized_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first key
D (Qz1a3.reached_trans _ _ _ _ _ _ Into At) U P ltac:(lia) A Floor (Ad key eq_refl) Key Opt).
Qed.
End Qz2268.

Module Qz2269.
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
Import Qz1d6c Qz2265 Qz225c Qz2233 Qz2267 Qz2268 Qz225e Qz21c8 Qz109f Qz101c Qz3 Qz1 Qz436 Qz46 Qz1ebf Qz17 Qz946 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_move_input input ctxt initial k main start (h x o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
target_location o ev msg bs ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables h bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first /\
exists key,has_word x(strlit "originator")key /\separated_block_account_key bs key /\
has_word x(strlit "beneficiary")(ev+n2w 240)%w /\separated_block_account_key bs (ev+n2w 240)%w /\
args=[Var Local(strlit "originator");Var Local(strlit "beneficiary");Var Local(strlit "bal")].
Proof.
intros D boot Sys Hit U P M Eq B Loc Floor Order Time Init At Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Sep:separated_block_account_key bs (ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(lreach_reached _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
split.
2:{ destruct(destruct_before_getter input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here (or_intror(or_introl eq_refl)) (Early _ _ At))
as(y & key & _ & _ & Addr & Orig & Key & _ & Next).
exists key;refine(conj _ (conj Key(conj _ (conj Sep _)))).
- unfold has_word;rewrite(lreach_lkeep (strlit "originator") first_getter y site x ltac:(vm_compute;reflexivity) Next);exact Orig.
- unfold has_word;rewrite(lreach_lkeep (strlit "beneficiary") first_getter y site x ltac:(vm_compute;reflexivity) Next);exact Addr.
- pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Arg.
destruct Arg as[<-|[]];reflexivity. }
refine(transfer_before_move h x ev bs pl rows n bo arr tx log builder msg fence first site args M
(proj1(proj1(proj1(proj2(proj2 B))))) Fr Init _ At Here).
clear At Here x site args.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Into) R Call)). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
exact(destruct_warm_transfer x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables).
- destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_ & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(alive_transfer_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Into) U P Call Bound Floor _ Sep eq_refl
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
- destruct(destruct_before_getter input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here (or_introl eq_refl) (Early _ _ At))
as(y & key & _ & _ & Addr & Orig & Key & _ & Next).
assert(Ax:has_word x(strlit "originator")key).
{ unfold has_word;rewrite(lreach_lkeep (strlit "originator") first_getter y site x ltac:(vm_compute;reflexivity) Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
exact(destruct_getter_transfer input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D (reached_trans _ _ _ _ _ _ Visit Atx) Here U P Mx Tables Ax Key Floor En Call Bound).
Qed.
End Qz2269.

Module Qz226a.
Import Ast.
Import Qz3 Qz99b Qz1db0 Qz99a.
Example move_initialized:
before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark ProofBatch0086.Qz1db0.before_journal_name (function_body guestFn_move_ether)=false.
Proof. vm_compute;reflexivity. Qed.
End Qz226a.

Module Qz226b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz3 Qz18f2 Qz1eb6 Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz115a Qz1eb5 Qzd6c Qz67b Qz1181 Qz9ec Qz6b7 Qz1175 Qz1173 Qz889 Qz18f4 Qz1eb8.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Theorem commit_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")address ->separated_account_commit_key tx address ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(returning_indexed_modify_state_commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from address (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold has_word in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.

Theorem transfer_commit_message {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ forall a,contained_word msg 176 a ->memory t a=memory z a.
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
assert(Key:exists address,has_word z(strlit "addr")address /\separated_account_commit_key tx address).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & _ & Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) Message).
Qed.
End Qz226b.

Module Qz226c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd6b Qz6b5 Qzdb Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1ebf Qz183 Qz17 Qz2ff Qz60f Qzd63 Qz7e Qzefa Qzd6c Qz67b Qz1181 Qz9fd Qz1d Qz6b0 Qz162 Qzd66 Qze1d.
Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
w2n bs+80<=w2n(table_address row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(reusable_address_unique s hp hp chosen row Ready(proj1 Linked));change(gas_cell s bs 72=Word(table_address chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Head:instance_segments row(table_address row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold segment_apart in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem indexed_optional_key_message input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start optional s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->separated_block_account_key bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(TxRange:separated_account_commit_key tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(returning_initialized_indexed_optional_with_message input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr
D At Releases Saved Low Live Sponge Key _ _ Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(table_address row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
Qed.
End Qz226c.

Module Qz226d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1aa9 Qz226b Qz226c Qz3 Qz1eb6 Qz1 Qz12c7 Qz16f4 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz1ec6 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz9ec Qz6b7 Qzde9 Qz1a2 Qz1ec3.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem initialized_move_message input ctxt initial k en fin value lower a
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
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
contained_word msg 176 a ->R fin /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Cell.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ memory x a=memory en a).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ now rewrite(f_equal fst Same:memory y=memory x).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
pose proof(heap_fold x hp h (table_heap_before _ _ _ _ Frame) Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact Word|unfold contained_word in Cell;lia].
- intros site args Here x body ls rt r y At (Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
assert(Out:R y /\forall p,contained_word msg 176 p ->memory y p=memory z p).
{ refine(returning_account_keeps_indexed_tables_and_message input ctxt initial k move en z y v bs pl rows n bo arr tx log builder msg fence first
D Root (entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)
(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables) Sponge _ Run).
intros u t val Visit Ready Read.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))as Time.
destruct(transfer_optional_read_address en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(indexed_optional_key_message input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first sender
D (reached_trans _ _ _ _ _ _ Root Visit) Releases Saved Time Ready Sponge From SenderRange Read).
- exact(indexed_optional_key_message input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first recipient
D (reached_trans _ _ _ _ _ _ Root Visit) Releases Saved Time Ready Sponge To RecipientRange Read). }
exact(conj(proj1 Out)(eq_trans(proj2 Out a Cell)Word)).
- intros u last rv Seen (Ready & Word) Run.
destruct(transfer_commit_message en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Range _ SenderRange)(Range _ RecipientRange) Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(eq_trans(Upper a Cell)Word)).
Qed.
End Qz226d.

Module Qz226e.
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
Import Qz1cb5 Qz993 Qz2a0 Qz1efb Qz221d Qz221f Qz9b7 Qzd62 Qz3 Qz1 Qz436 Qz22 Qz116e Qz1158 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qze93 Qz1aaa Qz2ff Qz60f Qzcfa Qz7e Qz50 Qz1a3 Qzdea Qzd6c Qz1183 Qz5 Qz1d Qz6b0 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).

Definition frozen_records_effect(s t:state 64 F):=RM t /\record_frame s t tx msg.
Lemma frozen_records_frame(s t:state 64 F):RM s ->state_frame t=state_frame s ->frozen_records_effect s t.
Proof. intros R E;exact(conj(proj1(query_frame bs pl rows n bo arr tx log builder msg fence first s t R E))(record_frame_data s t tx msg E)). Qed.
Lemma frozen_records_trans(s u t:state 64 F):frozen_records_effect s u ->frozen_records_effect u t ->frozen_records_effect s t.
Proof. intros(_ & A)(B & C);exact(conj B(record_frame_trans s u t tx msg A C)). Qed.
Lemma frozen_records_heap_words(s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->frozen_records_effect s t.
Proof. intros A B H D E Keep;exact(conj B(record_frame_heap s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma frozen_records_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
frozen_records_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T & _) & K).
split;[split;[exact T|]|exact K].
exact(record_frame_read s t bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key
R T (or_introl eq_refl) (or_introl eq_refl) M A Run).
Qed.
Local Abbreviation Q:=frozen_records_effect.
Local Abbreviation Move:=frozen_records_frame.
Local Abbreviation Join:=frozen_records_trans.

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma frozen_records_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(record_frame_block mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma frozen_records_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(frozen_records_mark true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(frozen_records_mark false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(frozen_records_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.

Theorem frozen_account_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
frozen_records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(frozen_records_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(frozen_records_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(frozen_records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(frozen_records_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(frozen_records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(frozen_records_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(frozen_records_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(frozen_records_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account) s Ms _
en last key v At (proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(account_block_key_frame_k s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(frozen_records_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
End Qz226e.

Module Qz226f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qzd6b Qz2223 Qz221e Qz226e Qz6b5 Qz3 Qz1 Qz2f4 Qz436 Qz31a Qz316 Qz1ebf Qz1192 Qz183 Qzc30 Qz5dd Qz60f Qz78e Qzd63 Qz19d Qz7e Qz115a Qzefa Qzc77 Qz116a Qzd6c Qz5 Qz1181 Qz9fd Qz1d Qz6b0 Qz162 Qzd66 Qz889 Qze1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->w2n key+27<=w2n bs+80 ->lookup_key s bs tx key.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.

Local Abbreviation account:=(function_body guestFn_get_account).
Local Example account_heap_checked:check_marks [] account=true /\writes_other_heap account=true /\
excludes_site mem_init_mark after_memory_init account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem covered_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start account s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->separated_block_account_key bs key ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
covered_step s t tx msg.
Proof.
intros D start At U P Run Time Floor Addr Range (R & Ix & _ & Links).
assert(Mode:lookup_key s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(key_facts_of_lookup s bs tx key Ix Mode)as(Tx & Bl).
destruct(frozen_account_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Floor key Tx Bl Addr R)as(_ & Frame).
destruct R as(hp & _ & _ & _ & H & _ & Hi & _).
destruct account_heap_checked as(Marks & Pure & No).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ At)as C.
destruct(returning_marked_heap_floor account s t (w2n hp) ret C Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(top & Pt & Le & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(covered_frame s t tx msg hp top H Pt Le Dom Byte (marked_links s tx Links) Frame).
Qed.
End Qz226f.

Module Qz2270.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qz221e Qz221d Qz1f42 Qzdb Qz3 Qz1 Qz16f4 Qz46 Qze15 Qz17 Qzded Qzc30 Qzefa Qzdeb Qz9fa Qzdee Qzd6c Qz1eb1 Qz18ab Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Theorem covered_peer_delete {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
record_offset spec<>24 ->record_offset spec<>56 ->remaining_links s tx ->covered_step s t tx msg.
Proof.
intros R Layout Member Slot Linked Ptr Map T Run Diff24 Diff56 Links.
pose proof(proj1 Map)as Code.
destruct(returning_transaction_delete_keeps_linked_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec r ret Layout Member Slot Linked Ptr Map T Run)as(Post & Cells & _).
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(covered_frame s t tx msg hp hp Ptr Stop (N.le_refl _) Domain Byte Links _).
refine(record_frame_rows s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- destruct(linked_member_delete s t hp r ret (proj1 Linked)(proj2 Linked)Code T Run)as(Deleted & _).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
pose proof(heap_fold s hp frontier Ptr Heap)as Id;subst frontier.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=r)by(apply(reusable_address_unique s hp hp row r Ready (proj1 Linked));congruence).
now subst row. }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(table_address r)ret Layout Member Slot Map T Run Contents)as(_ & Keep & _).
destruct Layout as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & Top & Fit & _).
unfold gas_cell;apply(Keep fence (w2n first-w2n fence));[right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- intros peer Kind;apply Cells;destruct Kind as[->| ->];cbn;lia.
- intros peer Kind cap other Heap Other Row b len a Seg Cell.
pose proof(heap_fold s hp cap Ptr Heap)as Id;subst cap.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
assert(Different:peer<>spec)by(intro Eq;subst spec;destruct Kind as[->| ->];[apply Diff24|apply Diff56];reflexivity).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
apply(runtime_delete_writes s t r hp ret (proj1 Linked)Code T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qz2270.

Module Qz2271.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qzd6b Qz2223 Qz2270 Qz221e Qz2220 Qzdb Qz3 Qz17a7 Qzd57 Qzdd9 Qz17 Qz1174 Qz2ff Qzd63 Qz7e Qz115a Qz51 Qzefa Qz17a3 Qzd6c Qz1172 Qz9fd Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qze1d.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem covered_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(covered_data s t tx msg Early Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(covered_trans s z t tx msg _ (covered_trans z last t tx msg _
(covered_data last t tx msg (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)))).
+ refine(covered_frame s z tx msg hp stop Ptr Stop (proj1 Span) Domain Byte (marked_links s tx Links) _).
exact(record_frame_owned s z bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes
Layout Tables Ptr Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia))).
+ exact(covered_peer_delete z last bs pl rows n bo arr tx log builder msg fence first stop storage_outer_row row value
Tables Member Slot Selected Stop M T Eval ltac:(discriminate) ltac:(discriminate)
(marked_links z tx (fun spec I=>RowFrame spec I (Links spec I)))).
Qed.
End Qz2271.

Module Qz2272.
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
Import Qz2221 Qz16f4 Qz1aab Qz50 Qz51 Qzf0b Qz67b Qzde9.
Import Qz221e Qz2222.
Open Scope N_scope.

Definition transfer_step {F}(s t:state 64 F)bs tx msg fence first :=
covered_step s t tx msg /\relocation_step s t bs tx msg fence first.

Lemma transfer_data {F}(s t:state 64 F)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_step s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(covered_data s t tx msg D A B)(relocation_data s t bs tx msg fence first D A B)).
Qed.

Lemma transfer_trans {F}(s x t:state 64 F)bs tx msg fence first:
transfer_step s x bs tx msg fence first ->transfer_step x t bs tx msg fence first ->
transfer_step s t bs tx msg fence first.
Proof.
intros(C & R)(E & S);exact(conj(covered_trans s x t tx msg C E)(relocation_trans s x t bs tx msg fence first R S)).
Qed.
End Qz2272.

Module Qz2273.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd6b Qz2222 Qz1a59 Qzdb Qz3 Qz18f1 Qz1 Qz16f4 Qzd57 Qzdd9 Qz17 Qzded Qz1174 Qz1aa7 Qz2ff Qzd63 Qz7e Qz115a Qzefa Qz18bb Qz18a1 Qzddf Qz1eae Qzd6c Qz1705 Qz1172 Qz67b Qz9fd Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qze1d Qz4b.
Open Scope N_scope.


Lemma relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
relocation_step s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X R RX)as Tables.
assert(J:O log journal_bytes).
{ left;unfold base;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
split.
- apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(reserved_tables_across_journal s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I L p W.
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_ & _ & End);unfold contained_word in W;apply Write;lia.
Qed.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem relocation_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
relocation_step s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(relocation_trans s z t bs tx msg fence first _ (relocation_trans z last t bs tx msg fence first _
(relocation_frame last t _ _ _ _ _ End))).
- refine(relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+ destruct(owning_supported_set z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
+ destruct(owning_heap_read_set false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) W).
Qed.
End Qz2273.

Module Qz2274.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qzd6b Qz2273 Qz2222 Qz1a59 Qzdb Qz3 Qz17a7 Qzd57 Qzdd9 Qz17 Qzded Qz1174 Qz2ff Qzd63 Qz7e Qz115a Qzefa Qz18bb Qz1a4c Qz17a3 Qzd6c Qz1172 Qz9fd Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qze1d.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem relocation_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
relocation_step s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(relocation_data s t bs tx msg fence first Early Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(relocation_trans s z t bs tx msg fence first
(relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(relocation_trans z last t bs tx msg fence first _ (relocation_frame last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
destruct(reserved_linked_delete z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row (table_address row) value O (fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post & Saved & _).
+ intros _ h r H Bind ReadyR.
destruct Bind as((_ & Cell) & _ & _).
change(gas_cell z tx 32=Word(table_address r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(reusable_address_unique z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+ split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p (or_intror I) W).
Qed.
End Qz2274.

Module Qz2275.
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
Import Qz1cb5 Qzd6b Qz226f Qz2222 Qz1a59 Qz3 Qz1 Qz436 Qz22 Qz1ebf Qz1192 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz7e Qz18bb Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1181 Qz1d Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem optional_relocation input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
relocation_step s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);unfold contained_word in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.

Theorem account_relocation input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
relocation_step s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k (function_body guestFn_get_account) s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit (reached_root _ _) RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run)
as(Post & Own & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);unfold contained_word in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.

Theorem getter_relocation input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start (function_body guestFn_get_account) s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->separated_block_account_key bs key ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
relocation_step s t bs tx msg fence first.
Proof.
intros D start At U P Run Time Floor Addr Range (R & Ix & _ & Links).
assert(Mode:lookup_key s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(key_facts_of_lookup s bs tx key Ix Mode)as(Tx & Bl).
exact(account_relocation input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Floor key Tx Bl Addr R).
Qed.
End Qz2275.

Module Qz2276.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz2223 Qz2271 Qz221e Qzdb Qz3 Qz1ead Qzd57 Qz17 Qzdfe Qz1179 Qz115a Qz50 Qz51 Qzd6c Qz9ec Qz1eb3 Qz6b7 Qz6b0 Qz1175 Qz1173 Qz889 Qz18f4.
Import Qz2272 Qz2222 Qz2274 Qz2273 Qz2275.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem covered_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
transfer_step en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(transfer_data en t bs tx msg fence first Early Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(transfer_trans en caller t bs tx msg fence first _ (transfer_trans caller z t bs tx msg fence first _
(transfer_trans z last t bs tx msg fence first _ (transfer_data last t bs tx msg fence first (f_equal (@memory_globals F) Exit)
(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit))))).
+ exact(clear_prefix_effects en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(transfer_data caller z bs tx msg fence first (f_equal (@memory_globals F) Entry)
(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)).
+ exact(conj(covered_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End Qz2276.

Module Qz2277.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd6b Qz2223 Qz221e Qz2220 Qzdb Qz3 Qz18f1 Qz1 Qzd57 Qz17 Qzded Qz1174 Qz2ff Qzd63 Qz7e Qz115a Qz51 Qzefa Qzddf Qz1eae Qzd6c Qz1705 Qz1172 Qz9fd Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qze1d.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.
Theorem covered_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
destruct(runtime_set_with_key z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(top & target & Pt & Le & _ & _ & _ & TablesLast & _).
refine(covered_trans s z t tx msg _ (covered_trans z last t tx msg _
(covered_data last t tx msg (f_equal (@memory_globals F) End)(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)))).
- refine(covered_frame s z tx msg hp stop Ptr Stop (proj1 Span) Domain Byte (marked_links s tx Links) _).
exact(record_frame_owned s z bs pl rows n bo arr tx log builder msg fence first hp log journal_bytes
Tables (proj1 Layout) Ptr Own After Domain Byte (fun a Low Outside=>Write a (or_introl Low) ltac:(lia))).
- destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
refine(covered_frame z last tx msg stop top Stop Pt (proj1 Le) D B
(marked_links z tx (fun spec I=>RowFrame spec I (Links spec I))) _).
exact(record_frame_peer z last bs pl rows n bo arr tx log builder msg fence first account_row _ key value rv
(proj1 Layout) TablesLast Member ltac:(discriminate) ltac:(discriminate) Slot MapZ Tab Key Value Eval).
Qed.
End Qz2277.

Module Qz2278.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz2276 Qz2277 Qz221e Qzdb Qz3 Qz1eaf Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz7e Qz115a Qz50 Qz51 Qz65a Qz1eb5 Qz1eb4 Qzd6c Qz1705 Qz5 Qz9fd Qz9ec Qz6b7 Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qz18f4.
Import Qz2272 Qz2222 Qz2274 Qz2273 Qz2275.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem covered_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
transfer_step en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
transfer_step en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (transfer_trans en u v bs tx msg fence first Cov (transfer_data u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (transfer_trans en u v bs tx msg fence first Cov _))))).
exact(conj(covered_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
(relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (transfer_trans en u v bs tx msg fence first Cov _))))).
exact(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End Qz2278.

Module Qz2279.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz2278 Qz221e Qz226b Qz3 Qz18f2 Qz1eb6 Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz115a Qzd6c Qz1181 Qz9ec Qz6b7 Qz1175 Qz1173 Qz889 Qz18f4 Qz1eb8.
Import Qz2272 Qz2222 Qz2274 Qz2273 Qz2275.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Theorem covered_account_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")address ->separated_account_commit_key tx address ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
transfer_step en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from address (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold has_word in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.

Theorem covered_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ transfer_step z t bs tx msg fence first.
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
assert(Key:exists address,has_word z(strlit "addr")address /\separated_account_commit_key tx address).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & _ & Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)).
Qed.
End Qz2279.

Module Qz227a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz2223 Qz226f Qz221e Qz2279 Qz221d Qz3 Qz1eb6 Qz1 Qz12c7 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz1ec4 Qz17 Qz946 Qzdfe Qz944 Qz1ec6 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.
Import Qz2272 Qz2222 Qz2274 Qz2273 Qz2275.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem covered_move input ctxt initial k en fin value lower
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
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\transfer_step en fin bs tx msg fence first.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ transfer_step en x bs tx msg fence first).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live (transfer_data en en bs tx msg fence first eq_refl eq_refl eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(transfer_trans en x y bs tx msg fence first Word (transfer_data x y bs tx msg fence first Same Domain Byte)).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(transfer_trans en x y bs tx msg fence first Word (conj _ (relocation_heap x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Old].
refine(covered_frame x y tx msg hp top Ptr Pt (proj1 Span)
Dom Byte (marked_links x tx Links) _).
exact(record_frame_heap x y bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
Ptr Dom Byte (fun a _=>Old a)).
- intros site args Here x body ls rt r y At (Tables & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
split.
+ exact(indexed_transfer_get_account_invocation input ctxt initial k en fin _ lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low
Sponge Sender Recipient SenderRange RecipientRange Here x _ ls rt _ y At Tables Enter Run Flow).
+ assert(Seen:reached move en account z)by exact(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter).
assert(Key:exists key,has_word z(strlit "addr")key /\separated_block_account_key bs key).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(key & Addr & Range0).
refine(transfer_trans en x y bs tx msg fence first Word (transfer_trans x z y bs tx msg fence first (transfer_data x z bs tx msg fence first eq_refl eq_refl eq_refl) _)).
exact(conj(covered_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Root Seen) Releases Saved Run
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run)) Sponge Addr Range0
(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
(getter_relocation input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D (reached_trans _ _ _ _ _ _ Root Seen) Releases Saved Run
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run)) Sponge Addr Range0
(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))).
- intros u last rv Seen (Ready & Word) Run.
destruct(covered_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Range _ SenderRange)(Range _ RecipientRange) Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(transfer_trans en u last bs tx msg fence first Word Upper)).
Qed.
End Qz227a.

Module Qz227b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e66 Qz21e4 Qz226a Qz226d Qz1502 Qzd59 Qz319 Qz3 Qz2f5 Qz1 Qz437 Qz46 Qz46b Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz17 Qzdfe Qz60f Qz9e5 Qz19d Qz1db0 Qz7e Qz5 Qz67b Qz1181 Qz1d Qz9ec Qz6b7 Qz889.
Import Qz221e Qz227a.
Import Qz1ec7 Qz1aa4.
Import Qz2272.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.


Theorem move_records input ctxt s0 k lower en v t bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start move en ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
heap_in_range t /\indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\transfer_step en t bs tx msg fence first /\call_records en t tx msg /\
(forall p,scratchStart<=w2n p ->returning_witness_read_cell move en p ->memory t p=memory en p).
Proof.
intros D start U P Pro Whole Cut Live Journal Sender Recipient SR RR.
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
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
assert(Cell:contained_word msg 176 (msg+n2w 32)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(initialized_move_message input ctxt s0 k en t v lower _ block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 Cell)
as((Post & _ & _ & Fields) & Same).
split.
- destruct Post as(hp & _ & _ & _ & H & A & L & BT & TF & FM & MF & FH & _).
exists hp;split;[exact H|split;[change(2701132496<=w2n block)in Sponge;unfold sourceBase;lia|auto]].
- destruct(covered_move input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0)as(Tables & Cov).
split;[exact Tables|split;[exact Cov|]].
split.
2:{ intros p High Witness.
exact(proj2(initialized_indexed_move_high input ctxt s0 k en t v lower p block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 High Witness)). }
split;[exact Same|intros _;split;apply Fields;cbn[Qz889.tx_rows List.In];tauto].
Qed.
End Qz227b.

Module Qz227c.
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
Import Qz1d6c Qz21e4 Qz225d Qz1a44 Qz2269 Qz227b Qz21c8 Qz1f41 Qz1f42 Qz109f Qzd59 Qzd62 Qz319 Qz3 Qz2f5 Qz1 Qz436 Qz1bf Qz99a Qz17 Qzdfe Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz100d Qz1d.
Import Qz221e.
Import Qz1aa4.
Import Qz2272.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
target_location s ev msg bs ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\transfer_step x z bs tx msg fence first /\call_records x z tx msg /\
(forall p,scratchStart<=w2n p ->returning_witness_read_cell body (set_locals ls(dec_clock x)) p ->memory z p=memory x p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(destruct_move_input input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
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
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
destruct(move_records input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key (ev+n2w 240)%w
D U P Visit Call Bound (indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl SR RR)as(Range & Tables & Cov & Records & High).
exact(conj Range(conj Tables(conj (transfer_trans x y z bs tx msg fence first (transfer_data x y bs tx msg fence first eq_refl eq_refl eq_refl) Cov)
(conj (call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl)Records) High)))).
Qed.

Theorem destruct_after_move input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
target_location s ev msg bs ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Writers Run.
refine(destruct_after_getters input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound)as(Range & _ & _ & Records & _).
exact(conj Range(call_records_trans s x z tx msg Rx Records)).
Qed.

Theorem destruct_move_from_head input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b s ->
target_location s ev msg bs ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
head_orders msg tx s ->remaining_links s tx ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.map strlit ["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links.
destruct(head_transfer_rows base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Links)as(Init & Journal).
exact(destruct_after_move input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal).
Qed.
End Qz227c.

Module Qz227d.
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
Import Qz21e4 Qz2226 Qz21e8 Qz109f Qz5dc Qz319 Qz3 Qz2f5 Qz2f4 Qz352 Qz16f4 Qze5 Qzd8a Qz22 Qz31a Qz316 Qz5da Qz17 Qz5dd Qz1adc Qz2ff Qz78e Qz31f Qz7e Qz1a3 Qz5 Qz100d Qz1d Qz162 Qze1d Qz4b.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Definition emit_site(q:prog 64):=match q with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Example heap_checks:forallb(excluded_entry emit_site Qz5da.writer_family)(functions guestAst)=true /\
check_marks [] opcode=true /\writes_other_heap opcode=true /\excludes_site mem_init_mark after_memory_init opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma destruct_emit_floor {F}(h x:state 64 F)hp q args:
mapped h ->heap_ptr_at h hp ->w2n hp<=w2n heap_limit ->
lreach opcode h q x ->calls_here q(strlit "emit_transfer_log")args ->
forall stop,heap_ptr_at x stop ->w2n hp<=w2n stop.
Proof.
intros M H Hi Trail Here stop Stop.
destruct heap_checks as(Table & Marks & Pure & NoInit).
assert(NoReset:forall p y argv,reached opcode h p y ->calls_here p(strlit "mem_init")argv ->False).
{ intros p y argv Visit In;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 M) NoInit Visit)as Off.
destruct p;cbn[calls_here]in In;try contradiction;destruct In as[-> _];discriminate Off. }
assert(Mark:emit_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(runtime_heap_floor opcode h (w2n hp)(proj1 M) NoReset emit_site Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) q x (lreach_reached _ _ _ _ Trail) Mark)as(u & Ptr & Bound).
rewrite(heap_fold x u stop Ptr Stop);exact(proj1 Bound).
Qed.

Lemma destruct_emit_call input ctxt s0 k h x z hp ev tx msg q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start opcode h ->frame_record ev ->active_child h ev ->
heap_ptr_at h hp ->w2n hp<=w2n heap_limit ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
lreach opcode h q x ->calls_here q(strlit "emit_transfer_log")args ->
heap_in_range x ->
owned_merge_log x ev (fun p=>record_word x tx msg p \/p=(ev+n2w 88)%w) ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
heap_in_range z /\call_records x z tx msg.
Proof.
intros D start Root Fr Ev H Max Msg Tx Trail Here Range Layout En Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(lreach_reached _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active At))Ev)as Ex.
pose proof(destruct_emit_floor h x hp q args Mh H Max Trail Here)as Floor.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(Fit:forall top,heap_ptr_at y top ->w2n msg+176<=w2n top /\w2n tx+72<=w2n top).
{ intros top Ptr;specialize(Floor top Ptr);lia. }
assert(Back:forall p,record_word y tx msg p ->record_word x tx msg p).
{ intros p [A|(spec & Kind & [Slot|(top & r & base & len & Hp & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right].
exists top,r,base,len;exact(conj Hp(conj Slot(conj(truncate_row_data y x top r eq_refl eq_refl eq_refl Tr)(conj Seg Cell)))). }
assert(Ly:owned_merge_log y ev (fun p=>record_word y tx msg p \/p=(ev+n2w 88)%w)).
{ destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros p [W|R];apply Clear;auto. }
destruct(emitter_records input ctxt s0 k y z ev tx msg v D M (reached_trans _ _ _ _ _ _ Root Into)
Fr Ex Range Fit Ly Call)as(Post & Keep).
exact(conj Post(call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl) Keep)).
Qed.
End Qz227d.

Module Qz227e.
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
Import Qz2223 Qz221e Qz221d Qz3 Qz2f4 Qz31a Qz316 Qz17 Qz5dd Qz78e Qz50 Qzc77 Qz5 Qz1181 Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Local Abbreviation warm:=(function_body guestFn_warm_address).
Local Abbreviation alive:=(function_body guestFn_is_account_alive).
Local Example checks:forall p,p=warm \/p=alive ->
check_marks [] p=true /\writes_other_heap p=true /\excludes_site mem_init_mark after_memory_init p=true.
Proof. intros p [->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma covered_frozen (x y z:S)p v bs pl rows n bo arr tx log builder msg fence first:
p=warm \/p=alive ->mapped x ->state_frame y=state_frame x ->
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,y)=(Some(panSem.Return v),z) ->record_frame y z tx msg ->covered_step x z tx msg.
Proof.
intros Name M E ((hp & _ & _ & _ & H & _ & Hi & _) & _ & _ & Links) Run Fr.
destruct(checks p Name)as(Marks & Pure & No).
assert(C:code y=guest_table)by(change(code(state_frame y)=guest_table);rewrite E;exact(proj1 M)).
assert(Ptr:heap_ptr_at y hp)by(change(heap_ptr_at(state_frame y)hp);rewrite E;exact H).
destruct(returning_marked_heap_floor p y z (w2n hp) v C Marks Pure No
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi))) Run)as(top & Pt & Le & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(covered_frame x z tx msg hp top H Pt Le
(eq_trans Dom (f_equal (@memaddrs 64 _)E))(eq_trans Byte (f_equal (@be 64 _)E))
(marked_links x tx Links)(record_frame_trans x y z tx msg (record_frame_data x y tx msg E) Fr)).
Qed.
End Qz227e.

Module Qz227f.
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
Import Qz2223 Qz221e Qz2260 Qz225e Qz221d Qz3 Qze5 Qzd8a Qz17 Qz31f Qz7e Qz51 Qz5 Qz1181 Qz100d Qz191 Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).



Lemma covered_emit_prefix (h x:S) ev bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped h ->active_child h ev ->frame_record ev ->R h ->(w2n addr+8<=w2n ev \/addr=(ev+n2w 88)%w \/addr=(ev+n2w 136)%w) ->
(forall q u f argv p ls rt z v,lreach opcode h q u ->calls_here q f argv ->
List.In f emit_writers ->Qz7e.entry_call u f argv p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
R u ->R z /\covered_step u z tx msg /\memory z addr=memory u addr) ->
caller_path emit_mark emit_phrase x opcode h ->
R x /\covered_step h x tx msg /\memory x addr=memory h addr.
Proof.
intros R M Ev Fr I Place Writers At.
set(P:=fun u:S=>R u /\covered_step h u tx msg /\memory u addr=memory h addr).
refine(before_destruct_emit h x ev P M Ev Fr
(conj I (conj (covered_data h h tx msg eq_refl eq_refl eq_refl) eq_refl)) _ _ _ At).
- intros s t E (T & A & Word).
pose proof(f_equal (@memory_globals _)E:memory_globals t=memory_globals s)as Data.
pose proof(f_equal (@memaddrs 64 _)E:memaddrs t=memaddrs s)as Dom.
pose proof(f_equal (@be 64 _)E:be t=be s)as Byte.
exact(conj(indexed_transfer_tables_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte T)
(conj (covered_trans h s t tx msg A (covered_data s t tx msg Data Dom Byte))
(eq_trans (f_equal (fun d=>fst d addr) Data) Word))).
- intros s t Op Keep (T & A & Word).
pose proof(transfer_operand s t bs pl rows n bo arr tx log builder msg fence first Op T)as Post.
split;[exact Post|split;[|exact(eq_trans(Keep addr Place)Word)]].
destruct Op as(G & D & B & W).
destruct T as(Tables & _ & _ & Links).
pose proof Tables as(hp & _ & _ & _ & H & _ & Hi & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
refine(covered_trans h s t tx msg A (covered_frame s t tx msg hp hp H Stop (N.le_refl _) D B (marked_links s tx Links) _)).
exact(record_frame_heap s t bs pl rows n bo arr tx log builder msg fence first hp Tables (proj1 Post)
H D B (fun a _ E=>W a (N.le_trans _ _ _ E Hi))).
- intros q u f argv p ls rt z v Hit H Name En Run (T & A & Word).
destruct(Writers q u f argv p ls rt z v Hit H Name En Run T)as(Post & Cov & Keep).
exact(conj Post(conj (covered_trans h u z tx msg A Cov) (eq_trans Keep Word))).
Qed.
End Qz227f.
