From Candidate Require Import ProofBatch0086 ProofBatch0053 ProofBatch0046 ProofBatch0026 ProofBatch0018 ProofBatch0000 ProofBatch0014 ProofBatch0015 ProofBatch0024 ProofBatch0047 ProofBatch0043 ProofBatch0038 ProofBatch0082 ProofBatch0034 ProofBatch0001 ProofBatch0054 ProofBatch0004 ProofBatch0087 ProofBatch0021 ProofBatch0042 ProofBatch0013 ProofBatch0075 ProofBatch0055 ProofBatch0057 ProofBatch0059 ProofBatch0060 ProofBatch0012 ProofBatch0023 ProofBatch0005 ProofBatch0037 ProofBatch0063 ProofBatch0067 ProofBatch0006 ProofBatch0056 ProofBatch0073 ProofBatch0044 ProofBatch0009 ProofBatch0051 ProofBatch0077 ProofBatch0069 ProofBatch0074 ProofBatch0064 ProofBatch0058 ProofBatch0071 ProofBatch0036 ProofBatch0076 ProofBatch0084 ProofBatch0045 ProofBatch0027 ProofBatch0022 ProofBatch0033 ProofBatch0062 ProofBatch0068 ProofBatch0052 ProofBatch0030 ProofBatch0066 ProofBatch0079 ProofBatch0035 ProofBatch0039 ProofBatch0070 ProofBatch0041 ProofBatch0080 ProofBatch0011 ProofBatch0007 ProofBatch0049 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0016 ProofBatch0020 ProofBatch0065 ProofBatch0061 ProofBatch0003 ProofBatch0025 ProofBatch0008 ProofBatch0078 ProofBatch0028 ProofBatch0083 ProofBatch0072 ProofBatch0081 ProofBatch0019 ProofBatch0010 ProofBatch0048 ProofBatch0031 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1e80.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dcb Qzd02 Qz9af Qz9b0 Qz9f7 Qz342 Qz9fa Qz257 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz1e3 Qz30f Qza01 Qz84f.
Open Scope N_scope.
Local Opaque evaluate.

Example destroy_requires_initialization:
before_cut tail_marker ProofBatch0086.Qz1dcb.journal_entry_mark
ProofBatch0086.Qz1dcb.before_journal_name (function_body guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_destroy_key input ctxt s0 k en bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_destroy_storage)en ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
forall p u,reached(function_body guestFn_destroy_storage)en p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)
as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in G;injection G as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End Qz1e80.

Module Qz1e81.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e80 Qz1dcb Qzd02 Qz9af Qz9b0 Qz9f7 Qz342 Qz9fa Qz257 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz1e3 Qz30f Qza01 Qz84f Qz5d6 Qz5d4 Qz1bc1 Qz1bc2 Qzd6c Qzd6e Qz45f Qz26 Qzd81 Qz9b.
Open Scope N_scope.
Local Opaque evaluate.

Theorem tail_transaction_floor input ctxt s0 k st p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->exists log,w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) At)),BG in B;injection B as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;exact(conj Pt Size)).
destruct(tx_floor_in_attempt st _ C Floor(initialized_attempt_tx_zero input ctxt s0 k st D Init)_ _ At)as(w & W & Bound).
rewrite T in W;injection W as <-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End Qz1e81.

Module Qz1e82.
Import Base.
Import Ast.
Import Qz1e27 Qz9b0 Qz1dcb.
Example written_after_initialization:
before_cut tail_marker ProofBatch0086.Qz1dcb.journal_entry_mark ProofBatch0086.Qz1dcb.before_journal_name written_binding=false.
Proof. vm_compute;reflexivity. Qed.
End Qz1e82.

Module Qz1e83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2be Qz257 Qz248 Qz342 Qz5d5 Qz9af Qz9b0 Qz1e Qz1dd Qz1d0 Qz1e3 Qz15 Qz84f Qz7d2 Qz9f7 Qz1a0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import Qz1e27 Qz1dc0 Qz1dc1 Qz1e5f Qz1e7c Qz1e7b Qz1dac Qz1dab Qz1dc7 Qz186a Qz1e03 Qz85c Qz1e81 Qze0e Qzf20 Qzd6c Qzd6e Qz5d6 Qz5d4 Qz45f Qz26 Qza01 Qz310 Qzd02 Qz9fa Qz1dcb Qz1029 Qz5d5 Qz1e Qze13 Qzd80 Qz819 Qza12 Qzd77.
Import Qz1e82 Qzb Qz1038 Qz9b Qz30f.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Theorem written_storage_key {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists st key log,reached Qz15.entry_call start initialized_attempt_tail st /\
reached initialized_attempt_tail st after_set_for gate /\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(written_allocation_origin start en gate written M Base Root Prefix W)as(pre & At & H & Rest).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M)Good written_after_initialization At)as(q & st & Q & Visit & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_tail_journal start st M Base Visit)as(key & log & stop & (Buf & J & Cap & Top) & Gap & Size).
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers & _).
destruct(observed_output_floor constructor_binding initialized_attempt_tail st pre written_binding (w2n log+journal_bytes)
Writers (path_code _ _ (proj1 M) _ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists st,key,log;exact(conj Visit(conj(reached_trans _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.

Theorem authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n written /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
destruct(written_storage_key start en gate written M (Qz45f.declaration_base _ _ _ D) Root Prefix W)as(st & key & log & Visit & Path & Buf & J & Gap & Fit).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base & BG & Key).
rewrite Key in Buf;injection Buf as <-.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.




Definition registered_code_rows {F}(s:state 64 F) written second a d:=
exists bs tx msg fence first owns,runtime_tables_owning s bs tx msg fence first owns /\
(exists bytes,52<=bytes /\owns(block_key_address bs)bytes) /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.

Theorem initialized_code_rows input ctxt s0 k en gate written second p u a d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->registered_code_rows u written second a d ->code_peer_catalog u written second a d.
Proof.
intros D start Root Prefix W Here (bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk & Old & Before).
set(addr:=block_key_address bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr /\n=52)),addr.
split;[exact(runtime_owns_prefix u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b & n & O & Lo & Hi);exists b,n;auto.
Qed.
End Qz1e83.

Module Qz1e84.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz10e2 Qz1038 Qz102a Qz197 Qz2ef Qzd12 Qza1 Qz505 Qz1d0 Qz1dd Qzf Qzd Qz1029 Qz125c Qz1033 Qzd13 Qz1b8 Qz1e2 Qz9a8 Qz143a Qz1e3 Qz1e Qzd5 Qz1a0 Qz8a Qzb0 Qz847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1265 Qz1e7f Qza12 Qz9a7 Qz1dbf Qz30f Qze83 Qzf20 Qzd8d Qz1a0 Qz1700 Qzd81 Qz89e Qzd7b Qz9cd Qz2be Qzf12 Qz96 Qz819 Qzc4 Qz12c Qz1bd Qz2ef Qz848 Qzb Qz9b Qzd7f Qzdfe Qzc45 Qz1901 Qzd77 Qzd7d.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1518 Qz176f Qz1210 Qza01 Qz186a Qz1dab Qzc42 Qzd75 Qz1dac Qz17de Qz1e5d Qz1e83 Qz1e7b Qz1e03.

Lemma lookup_key_group_frame {F}(s t:state 64 F)bs tx msg fence first owns bytes:
runtime_tables_owning s bs tx msg fence first owns ->owns(block_key_address bs)bytes ->52<=bytes ->
w2n(block_key_address bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t(w2n(block_key_address bs))52 ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp & os & fs & ws & H & A & Cap & Bs & Tx & Fence & Msg & Bound & _).
pose proof(block_key_above_record bs ltac:(lia))as KLow.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tabs H)as(old & fresh & warm & _ & _ & _ & Group & Frame).
apply(Frame t hp);try solve[unfold heap_ptr_at;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r & b & n & I & Seg & Word)]]].
- left;unfold contained_word in Old;lia.
- right;unfold contained_word in New;lia.
- right;unfold contained_word in Mslot;lia.
- pose proof(proj2(proj1 Group r I) _ _ _ _ O Seg)as Apart.
unfold contained_word in Word;unfold segment_apart in Apart;lia.
Qed.

Lemma code_mark_pair_before {F}(s u:state 64 F) ls q xs hp written second a d buf:
mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n written ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
let e:=set_locals ls(dec_clock u) in heap_ptr_at e hp ->
instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
heap_ptr_at s hp /\instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(code_mark_prefix s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia) Lex Call)as(_ & _ & G & D & B & W).
split;[unfold heap_ptr_at in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(instance_span e hp row c n (proj1(proj1 Group row I)) Seg))as Low.
symmetry;apply W;right;unfold contained_word in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia.
Qed.
End Qz1e84.

Module Qz1e85.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd8 Qz1dd7 Qz1dcd Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz12dc Qzfe8 SiteEm Qz1029 Qz125c Qz1d0 Qz30f Qz1dd Qz15 Qz1e Qzd Qzf Qz2ef Qz1700 Qz1038.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dd9 Qz1ddc Qz163f Qz1640 Qz310 Qz248 Qz1e2 Qz10bb Qz1e3.

Import Qzc4.
Definition code_operand(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40)
|_=>false end.
Example delegated_code_check:
forallb(fun p=>negb(code_operand p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "get_code") ||
forallb(fun p=>negb(code_operand p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_code_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "get_code") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_get_code)u /\ lreach(function_body guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qz1e85.

Module Qz1e86.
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


Import Qz85c Qz1de3 Qzb Qz12c.
Import Qz1974 Qz1029.
Import Qz1cae Qz125c.
Import Qz1e01 Qz1e00 Qz1dac Qz1dec Qz1a0 Qz9b Qza12 Qz30f.
Definition selector_writer(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:
invariant_check pure_statement selector_writer selection_test=true.
Proof. vm_compute;reflexivity. Qed.




Theorem selected_key_above_arrays {F}(s chosen:state 64 F) written second tab key:
mapped s ->authorization_tables s written second ->(tab=written \/tab=second) ->
has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
authorization_array_end chosen tab=authorization_array_end s tab ->
authorization_array_end chosen tab<=w2n key.
Proof.
intros M(hp & a & b & Ptr & A & Cap & Pair) Table Zero Run K NZ Frame.
destruct(selection_recovers_key s chosen key M Zero Run K NZ)as(ls & z & _ & _ & Recover & _).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(successful_authority_at_entry_heap (set_locals ls(dec_clock s)) z hp _ M Ptr A Cap Recover Nonzero)as(Eq & _);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(authorization_array_end_bounded s hp (auth_row written a)(proj1(proj1 Pair _ (or_introl eq_refl)))).
- exact(authorization_array_end_bounded s hp (auth_row second b)(proj1(proj1 Pair _ (or_intror(or_introl eq_refl))))).
Qed.
End Qz1e86.

Module Qz1e87.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz785 Qz489 Qza1 Qz1974 Qz30f Qz125c Qz102a Qz1029 Qzf Qz1d0 Qz1dd Qz487 Qz483 Qz1248 Qz1deb Qz1e00 Qz78f.

Section Prefix.
Variables (mark leaf:prog 64->bool)(callee:funname->bool).
Definition contains_mark(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=
if contains_mark p then match p with
| Dec _ _ _ a=>before_setter a
| DecCall _ _ f _ a=>negb(mark p) &&callee f &&before_setter a
| Seq a b=>before_setter a &&before_setter b &&(negb(contains_mark b)||(negb(contains_mark a) &&invariant_check leaf callee a))
| If _ a b=>before_setter a &&before_setter b
| Call (Some(_,None)) _ _=>true
| _=>false end else true.

Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->calls_here p f xs ->preserves_lexical_invocation root start P p f xs.

Lemma marked_in p s q (u:state 64 F):lreach p s q u ->mark q=true ->contains_mark p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.

Theorem before_setter_sound p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->
lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(marked_in _ _ _ _ Path Hit)as Seen;
cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;
destruct(lreach_first _ _ _ _ Path)as[(_ & ->)|(v & z & Step & Rest)];try exact Live;
pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st (set_var m val st) eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L & R) & Pre);inversion Step;subst.
+ eapply IHp1;eassumption.
+ pose proof(marked_in _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent & Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(lexical_phrase_check p1 st P same leaf callee _ _ p1 Full st None _ (lr0 _ _) Live _ Logic.I);[| |assumption].
* intros node Ok x o endp Local;exact(leaves node Ok x o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
* intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(marked_in _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L & R);inversion Step;subst;
match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off & C) & B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _ =>
lazymatch goal with E:Qz1d0.entry_call st ?f ?xs ?body ?ls ?rt,
Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst =>
exact(same fin dst eq_refl (calls site f xs Off C (conj eq_refl eq_refl) st body ls rt _ fin At Live E Bdy Logic.I)) end end.
Qed.
End Prefix.

Definition inserts_into (name:mlstring)(p:prog 64):=match p with
| Call _ f (Var Local k::_)|DecCall _ _ f (Var Local k::_) _=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name)
| _=>false end.
Definition before_written_writer(f:funname):=existsb(fun n=>bool_decide(f=n))
(map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition before_second_writer(f:funname):=before_written_writer f ||existsb(fun n=>bool_decide(f=n))
(map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:
before_setter(inserts_into(strlit "written"))pure_statement before_written_writer valid_authority_body=true /\
before_setter(inserts_into(strlit "set_for"))pure_statement before_second_writer valid_authority_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1e86 Qz1dec Qz1dac Qz12c Qz505 Qz1e Qz2ef Qz1e3 Qz30f Qza2 Qzb Qz1de3 Qz1038.
Open Scope N_scope.
End Qz1e87.

Module Qz1e88.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd8 Qz1dd7 Qz1dcd Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz12dc Qzfe8 SiteEm Qz1029 Qz125c Qz1d0 Qz30f Qz1dd Qz15 Qz1e Qzd Qzf Qz2ef Qz1700 Qz1038.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dd9 Qz1ddc Qz163f Qz1640 Qz310 Qz248 Qz1e2 Qz10bb Qz1e3.

Import Qzc4.
Import Qz102a Qz1de1 Qz1ddb Qz17aa Qzf20 Qz1dde Qz1265 Qz2ef Qz1a0.
Import Qz1e7d Qz1e85 Qz1e7b Qz1e7a Qz987 Qz7f2 Qz310 Qz1e87.
Definition read_mark(p:prog 64):=account_mark p ||code_operand p.
Definition reader_name g:=existsb(fun k=>bool_decide(g=k))account_mark_names ||bool_decide(g=strlit "get_code").
Example query_mark_declarations:
forallb(declaration_origin (contains_mark read_mark) reader_name)(functions guestAst)=true /\
forallb(fun g=>negb(contains_mark read_mark(bodyof g)))query_names=true /\
forallb(fun g=>forallb(fun p=>negb(code_operand p))(subs(bodyof g)))account_mark_names=true /\
forallb(fun p=>negb(account_mark p))(subs(function_body guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem query_mark_owner {F} root(e s:state 64 F)q:
contains_mark read_mark root=false ->code e=guest_table ->reached root e q s ->read_mark q=true ->
(exists g,In g account_mark_names /\reached root e(bodyof g)s) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl & _ & Readers & Code).
assert(Has:forall p z,lreach p z q s ->contains_mark read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(activation_split _ _ _ _ At)as[L|(node & u & g & xs & b & ls & rt & Prior & Here & Enter & L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(path_code _ _ C _ _ Prior)as Cu.
pose proof(marked_call_origin (contains_mark read_mark) reader_name Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold reader_name in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k & I & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_ (lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(code_operand q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners)) _ I)as Head.
pose proof(leading_mark_at_entry _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.

Lemma field_read_mark site args: calls_here site(strlit "htab_set")args ->
existsb(fun d=>matches_table d args)query_fields=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field & Fld & Match).
rewrite(matched_arguments _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];
destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.

Lemma allowed_set_fields site args: calls_here site(strlit "htab_set")args ->foreign_query_set site=false ->
existsb(fun d=>matches_table d args)query_fields=true.
Proof.
intros Here Good;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>matches_table d args)query_fields)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.

Lemma checked_query_setter_reader {F} (root:prog 64)(e v:state 64 F):
excludes_site foreign_query_set query_member root=true ->
excludes_site(disallowed_parent setter_header(fun _=>false))(fun _=>true)root=true ->
setter_header root=false ->contains_mark read_mark root=false ->code e=guest_table ->reached root e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached root e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached root e(bodyof g)u) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header(fun _=>false)named_setter Decl Parents root e v (function_body guestFn_htab_set) C NoParents Off At eq_refl)
as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 query_origin_quote) _ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>matches_table d args)query_fields=true).
{ exact(allowed_set_fields site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(query_mark_owner root e x site No C V(field_read_mark site args Here M)).
Qed.


Lemma query_name_member f:account_query f=true ->List.In f query_names.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition reader_checks f:=query_origin_checks f && negb(contains_mark read_mark(bodyof f)).
Example quoted_reader_checks:forallb reader_checks query_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma split_four a b c d:(a && b && negb c && negb d)%bool=true ->
a=true /\b=true /\c=false /\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.

Local Opaque bodyof excludes_site contains_mark setter_header query_member.
Theorem query_setter_reader {F} f(e v:state 64 F):
account_query f=true ->code e=guest_table ->reached(bodyof f)e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached(bodyof f)e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached(bodyof f)e(bodyof g)u) \/
exists getter,reached(bodyof f)e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(query_name_member f Q))as Check.
unfold reader_checks,query_origin_checks in Check.
destruct(split_four _ _ _ _ Check)as(A & B & Off & No).
exact(checked_query_setter_reader (bodyof f) e v A B Off No C At).
Qed.
End Qz1e88.

Module Qz1e89.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz10e2 Qz1038 Qz102a Qz197 Qz2ef Qzd12 Qza1 Qz505 Qz1d0 Qz1dd Qzf Qzd Qz1029 Qz125c Qz1033 Qzd13 Qz1b8 Qz1e2 Qz9a8 Qz143a Qz1e3 Qz1e Qzd5 Qz1a0 Qz8a Qzb0 Qz847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1265 Qz1e7f Qza12 Qz9a7 Qz1dbf Qz30f Qze83 Qzf20 Qzd8d Qz1a0 Qz1700 Qzd81 Qz89e Qzd7b Qz9cd Qz2be Qzf12 Qz96 Qz819 Qzc4 Qz12c Qz1bd Qz2ef Qz848 Qzb Qz9b Qzd7f Qzdfe Qzc45 Qz1901 Qzd77 Qzd7d.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1518 Qz176f Qz1210 Qza01 Qz186a Qz1dab Qzc42 Qzd75 Qz1dac Qz17de Qz1e5d Qz1e83 Qz1e7b Qz1e03.

Import SourceSemantics Parameters.
Import Qz1e84 Qz9af Qz9b0 Qz257 Qz15 Qz1dc7 Qz45f Qz26 Qz85c Qz1dc9 Qza01 Qz84f.

Theorem code_query_registration input ctxt s0 k en gate written second s q u xs ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate getcode s ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
(forall hp a d,heap_ptr_at s hp ->instance_group s hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows s written second a d) ->
query_setter_registration(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root)(lreach_reached _ _ _ _ Pre)) Getter)as Mg.
destruct(written_storage_key start en gate written M (Qz45f.declaration_base _ _ _ D)Root Pre W)
as(st & key & log & At & Tail & Sk & J & Old & Top).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(code_mark_pair_before s u ls q xs hp written second a d key Mg Order Key ltac:(lia) Path Here Ptr Pair)as(H & Before).
destruct(Rows hp a d H Before)as(bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h0 & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0 & _ & End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(code_mark_prefix s u q xs (block_key_address bs) Mg Key ltac:(pose proof(w2n_lt tx);lia) Path Here)as(_ & _ & G & Dom & Byte & Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(lookup_key_group_frame s (set_locals ls(dec_clock u)) bs tx msg fence first owns bytes Tables Buf Len ltac:(lia) G Dom Byte Words).
Qed.
End Qz1e89.

Module Qz1e8a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Lemma query_leaf_pair {F}(s t:state 64 F) f args body ls rt r written second:
mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->
terminal_query f=true ->
Qz1d0.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_tables t written second.
Proof.
intros Ms Base Order Leaf Enter (Setters & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data e t written second Order(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 Me) Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
exact(query_empty_pair e t written second r Me Order Pe Run Good).
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
exact(query_setter_pair s t args _ ls rt r written second Ms Order Pair Enter (Setters e (reached_root _ _)) Run Good).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
exact(query_get_code_pair e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
pose proof Pe as(hp & a & d & H & A & Cap & Gr);
pose proof(proj1(proj1(proj1 Gr _ (or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;
pose proof(authorization_tables_floor e written second hp Pe H)as Floor;
assert(Res:heap_resumes r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in *;tauto);
destruct(witness_heap_frontier e t hp r(proj1 Me)Base H ltac:(lia) A Cap Run Res)as(top & Pt & Al & Size);
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(authorization_tables_frame e t written second hp top Pe H Pt Al Size Dom Bt
(fun cell Low High=>Witness e t hp cell r (reached_root _ _) Pe H Low High Run Good)Order).
Qed.
Definition query_sound {F} root(en:state 64 F)written second(allow:funname->bool):=
forall f site args s body ls rt r t,allow f=true ->reached root en site s ->calls_here site f args ->
Qz1d0.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.

Lemma query_control {F} root(en:state 64 F)written second (allow:funname->bool):
mapped en ->w2n written<=w2n second ->query_sound root en written second allow ->
forall f site args s body ls rt r t,invariant_check pure_statement allow body=true ->
reached root en site s ->calls_here site f args ->Qz1d0.entry_call s f args body ls rt ->
query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Enter _ _ (reached_root _ _))as Full.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters & Codes & Witness).
refine(mapped_lexical_check _ e (fun x=>authorization_tables x written second) pure_statement allow Me
(fun x y _=>pair_same_data x y written second Order) _ _ Desc r t Pe Run _).
+ intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order (arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 Me) Lex) Ev) D B Live).
+ intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Call Ent _ _ (reached_root _ _)) as Child.
split;[intros v V;exact(Setters _ (reached_trans _ _ _ _ _ _ Child V))|split].
* intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Child V)).
* intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Child V)).
+ destruct r;[exact Good|contradiction].
Qed.

Lemma next_query d f:query_check(S d)f=true ->terminal_query f=true \/invariant_check pure_statement(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem checked_query_pair {F} root(en:state 64 F)written second depth:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
query_sound root en written second (query_check depth).
Proof.
intros M Base Order.
assert(Leaves:query_sound root en written second terminal_query).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(query_leaf_pair s t f args body ls rt r written second (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(next_query depth f Ch)as[Leaf|Desc].
+ exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+ pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At)Enter)as Id.
rewrite <-Id in Desc;exact(query_control root en written second (query_check depth) M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End Qz1e8a.

Module Qz1e8b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1e2d Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e7b Qz1e7a Qz1e8a Qz1e2f Qz1e2e Qz1dad Qzefb Qz377 Qz993 Qz98a Qzaf Qz5d6 Qz5d4 Qz1e79.
Definition registered_query_body {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->code_peer_catalog v written second a d).

Theorem query_gate_layout {F}(start parent gate e:state 64 F)written second f b:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate b e ->account_query f=true ->b=bodyof f ->
registered_query_body b e written second ->query_layouts b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id (Sets & Codes).
pose proof(lreach_reached _ _ _ _ Prefix)as Begin.
pose proof(reached_trans _ _ _ _ _ _ Begin Path)as Child.
pose proof(reached_trans _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(registered_query_setter f e v written second Q (path_code _ _ (proj1 M) _ _ Source));
[rewrite <-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:pointer_property(above_floor(w2n cell+8))v).
{ destruct Pv as(h & a & d & P & _ & Cap & _);unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(witness_decoder_from_arenas start v cell M Base Constants (reached_trans _ _ _ _ _ _ Source Visit) Floor
(fun x V=>Arena _ (reached_trans _ _ _ _ _ _ Child (reached_trans _ _ _ _ _ _ Visit V)))).
Qed.
End Qz1e8b.

Module Qz1e8c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12c Qzd Qz1908 Qzb Qzd6c Qz1e Qzc45 Qz2ef Qza0 Qz1d0 Qze66 Qz1707 Qzd81 Qz1188 Qzf Qza12 Qz848 Qz1a0 Qz89e Qz9b.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition committed_account_row:=Build_record_table 16 20 24 32.

Theorem commit_jset_reaches_account_setter {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->
exists inside last v hp row key value,
reached commit en table_set inside /\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\
state_frame t=state_frame last /\R inside /\reusable_instance_ready inside hp row /\
heap_ptr_at inside hp /\w2n hp<=w2n heap_limit /\
gas_cell inside tx 16=Word(table_address row) /\
has_word inside(strlit "t")(table_address row) /\has_word inside(strlit "key")key /\
has_word inside(strlit "value")value /\
(forall a,w2n heap_limit<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(runtime_jset_prepares_table_store commit en s t bs pl rows n bo arr tx log builder msg fence first
tab key value ret Map Layout Before After Log Cap T K V Visit Run)
as(inside & last & v & Seen & Eval & End & Live & Table & Key & Value & Old & High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
committed_account_row tab Live ltac:(unfold committed_account_row;cbn[tx_rows List.In];tauto)Fld)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.

Theorem returning_commit_jset_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->
memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(commit_jset_reaches_account_setter en s t bs pl rows n bo arr tx log builder msg fence first
ret Map Layout Before After Log Cap Visit Run)
as(inside & last & v & hp & row & key & value & Seen & Eval & End & _ & Ready & Heap & Fit & _
& Table & Key & Value & Older).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(reusable_set_high inside last hp row key value v Ready Heap Fit
(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End Qz1e8c.

Module Qz1e8d.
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
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem observed_commit_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)). }
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
apply(Lift v (state_frame v)eq_refl);exact(Same u v (path_mapped _ _ _ _ Map Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B (Lift (state_frame u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.

Import Qz1e8c Qz18d2.
Theorem registered_regular_commit_cells {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b & len & O & Fit)];[|exact(Kept b len a O Fit (Away a Wa))].
refine(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value a
Map _ Before After _ _ Visit Eval High).
+ exact(runtime_table_restriction u bs tx msg fence first owns _ (fun b len B=>Base b len(or_introl B))(proj1 R)).
+ rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+ rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.

Theorem registered_regular_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(registered_regular_commit_cells en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Key Query Included Room (fun a W=>or_intror(Cover a W))).
Qed.
End Qz1e8d.

Module Qz1e8e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qzfc9 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzf12 Qz7f5 Qzd81 Qz17d9 Qza1 Qza0 Qz1265 Qzf Qz1d0 Qzd8d Qza0f Qz1dd.
Import lemmas.
Import Qz1a0e Qzf20 Qzd7b Qzc45 Qz1bd Qz848 Qz89e Qzd80 Qz163e Qze93 Qz49e Qz49f Qz125c.

Import Qz1cae Qz306 Qz309 Qz463 Qz30c Qz30a Qz30f Qz1857 Qz5d8 Qz633 Qz432 Qz1ee Qz248 Qz459 Qz464 Qz1248 Qz1029 Qz2ef Qz1e3 Qz1d0.

Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Example commit_frontier_checks:check_marks [] commit_body=true /\writes_other_heap commit_body=true /\
excludes_site mem_init_mark after_memory_init commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1e8d Qz18bb Qz988 Qzdee Qzd6c Qz1901 Qzd77 Qz96 Qz190f Qz190a Qzd80 Qz12c Qz505 Qzd7d Qz81c Qzf20.
Definition commit_registration {F}(en:state 64 F)written second:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Qz190a.commit_rows en tx fence /\has_word en(strlit "addr")key /\owned_query 20 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
w2n msg+176<=w2n packet /\creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\
w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem commit_preserves_pair {F}(en t:state 64 F)written second rv:
mapped en ->w2n written<=w2n second ->
authorization_tables en written second ->commit_registration en written second ->
evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & key & R & Rows & Key & Owned & Included & Room & (J & JC) & Bounds & Before & Cover).
destruct Bounds as(BL & LB & BA & AT & AF).
set(watch:=fun cell=>exists row c k,List.In row [auth_row written a;auth_row second d] /\
instance_segments row c k /\contained_word c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len /\contained_word b len cell).
{ intros cell(row & c & k & I & Seg & (Lo & Hi));destruct(Cover row I c k Seg)as(b & len & O & L & U).
exists b,len;split;[exact O|unfold contained_word;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+journal_bytes)).
{ intros cell(row & c & k & I & Seg & (Lo & Hi)).
pose proof(proj1(instance_span en hp row c k (proj1(proj1 Group row I)) Seg))as Low.
destruct I as[<-|[<-|[]]];cbn [auth_row table_address]in Low;lia. }
destruct(registered_regular_commit en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv
M Key Owned Included Room Protected Away BL ltac:(lia) ltac:(lia) ltac:(lia) J JC R Rows Run)as(_ & (Final & _) & Keep).
destruct commit_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:allocated_through(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(resuming_marked_heap_floor _ _ _ _ _ (proj1 M) Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(group_data_frame en t hp top _ _ Group(proj1 Size) D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End Qz1e8e.

Module Qz1e8f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import Qz1ca2 Qzdfe Qz1e8a Qz1e8e Qz795 Qz87b.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Example authorization_getter_check:invariant_check pure_statement(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_getter_pair {F}(en t:state 64 F)written second rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
query_layouts getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Base Order Pair (Sets & Codes & Witness) Run.
refine(mapped_lexical_check getter en (fun v=>authorization_tables v written second) pure_statement(query_check 5) M
(fun x y _=>pair_same_data x y written second Order) _ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 M)Lex)Ev) D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(lreach_reached _ _ _ _ Path)as Visit.
refine(checked_query_pair getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ Visit Here Ent _ _ (reached_root _ _))as Enter.
split;[intros v V;exact(Sets _ (reached_trans _ _ _ _ _ _ Enter V))|split].
+ intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Enter V)).
+ intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Enter V)).
Qed.

Definition nonce_family:=Eval vm_compute in grow_preparation 14 [strlit "increment_nonce"].
Definition nonce_member f:=existsb(fun k=>bool_decide(f=k))nonce_family.
Example nonce_avoids_evm:forallb(excluded_entry raises_evm nonce_member)(functions guestAst)=true /\excludes_site raises_evm nonce_member nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem nonce_preserves_pair {F}(en t:state 64 F)written second r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
(forall x,reached nonce en getter x ->query_layouts getter x written second) ->
(forall x,reached nonce en commit x ->commit_registration x written second) ->
evaluate(nonce,en)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(returning_increment_nonce_frame en t rv (fun v=>authorization_tables v written second) M Pair _ _ _ _ _ Run).
+ intros x z E;change(authorization_tables (state_frame x) written second ->authorization_tables (state_frame z) written second);now rewrite E.
+ intros x z v At Live E;exact(returned_getter_pair x z written second v (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Live (Get x At) E).
+ intros x At(h & a & d & H & A & Cap & _);eauto.
+ intros x z h top At Live Fr.
refine(authorization_tables_frame x z written second h top Live (table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi) Order).
+ intros x z v At Live E;exact(commit_preserves_pair x z written second v (path_mapped _ _ _ _ M At)Order Live (Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (nonce,en)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach _ _ (proj1 nonce_avoids_evm) nonce en _ _ (proj1 M)(proj2 nonce_avoids_evm) At)as Bad;discriminate Bad.
Qed.
End Qz1e8f.

Module Qz1e90.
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
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz190f Qz18d2.
End Qz1e90.

Module Qz1e91.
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
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz190f Qz18d2.
Import Qz1a7b Qze6a Qze32 Qz1605.
Lemma linked_journal_target {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s h ->heap_ptr_at t top ->
w2n h<=w2n top ->owns log journal_bytes ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t h log ->
linked_transaction_target t dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Addr:table_address q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:truncate_row t top q).
{ eapply raise_row_bound;[|exact Span].
apply(truncate_row_segments s t hp q (conj Rq Ready) Dom Byte).
intros b len a Seg [Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold segment_apart in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(row=q)by(apply(reusable_address_unique t top top row q Item (proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End Qz1e91.

Module Qz1e92.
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
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e90 Qz190f.
Import Qz1e91 Qz1a7b Qz1a7c.
Theorem registered_mutable_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->linked_transaction_target s dst ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(Strong:linked_transaction_target en dst).
{ exact(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) Ptr Top (proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(registered_transaction_linked_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Mut Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Qz1e92.

Module Qz1e93.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdee Qzd6c Qzdba Qzd71 Qz12c Qz3c6.

Import Qz15f2.
Import Qze24 Qze32 Qz15fc Qz834 Qz82c.
Import Qz15fd Qzf26 Qze35 Qz1610 Qz1606 Qz817 Qze33 Qz15f5.
Import Qz1611 Qz1607 Qze6a Qz1605 Qz7f5 Qz2ef.
Import Qz123c Qzd8d.
Import Qz1613 Qz1612 Qz1614.
Import Qzb1 Qz2c1 Qz161c.
Import Qz161e Qz161d.

Import Qz161f.
Import Qz1620 Qz1624 Qz1623 Qz1622 Qzc8c Qz306 Qz309 Qz248 Qz633 Qz432 Qz15.
Import Qz1629 Qz162a.
Import Qz162b Qzf8b Qzd6e.
Import Qz162c Qz1b8 Qz1726.
Import Qz17c2 Qz17bf Qz17c4 Qz1630 Qz505 Qz7f8 Qza1 Qzf20 Qz9af Qz84f Qz257.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
Import Qz164a Qz163d Qz17c6 Qz17c1 Qz17be Qz164f Qz17c0 Qz1639 Qz1652 Qz1608 Qz162f Qz1650 Qz1657.
End Qz1e93.

Module Qz1e94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzf Qzd Qzb Qz1a0 Qz9b Qz769 Qz136 Qz96 Qzf11 Qz1b8 Qzd5 Qza12 Qz819 Qze32 Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_key_child_rows {F}(s t:state 64 F) floor child a b buf ret :
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=scratchStart ->
(forall r, r=a \/ r=b ->forall base len,instance_segments r base len ->segment_apart buf 64 base len) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros C Buf High ApartBuf (Low & End & _) (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
destruct(storage_key_range s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia) Run)as(_ & W).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s floor r ->truncate_row t floor r).
{ intros r Bound R;apply(truncate_row_segments s t floor r R D Bt).
intros base len addr Seg (Lo & Hi);specialize(ApartBuf r Bound base len Seg);unfold segment_apart in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_access_rows;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qz1e94.

Module Qz1e95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzf Qzd Qzb Qz1a0 Qz9b Qz769 Qz136 Qz96 Qzf11 Qz1b8 Qzd5 Qza12 Qz819 Qze32 Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz848 Qzf0f Qz12c Qzf20 Qzf14 Qz847 Qz1bd Qzc45 Qz1dd.
Lemma owned_segments_apart_child_rows {F}(s:state 64 F)bs tx msg fence first owns child floor a b:
runtime_tables_owning s bs tx msg fence first owns ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
forall r, r=a \/ r=b ->forall buf count base len, owns buf count ->instance_segments r base len ->segment_apart buf count base len.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.

inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

intros r [->| ->] buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia) buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib) buf n base len Own Seg).
Qed.
Import Qz1e94.
Theorem owned_storage_key_child_rows {F}(s t:state 64 F) bs tx msg fence first owns child floor a b buf ret :
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h & os & fs & ws & Hp & Al & Limit & Bs & Tx & Fence & Top & First & Gb & Gt & Or & Tr & Wr & Gr & Unique & Bounds).
pose proof(Bounds buf 64 Own)as(_ & _ & End).
apply(storage_key_child_rows s t floor child a b buf ret C B);[change(w2n heap_limit)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End Qz1e95.

Module Qz1e96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzf Qzd Qzb Qz1a0 Qz9b Qz769 Qz136 Qz96 Qzf11 Qz1b8 Qzd5 Qza12 Qz819 Qze32 Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdff Qzf20 Qz1e95 Qz1a87 Qzdee Qzd6c Qza0c Qzf63.
Theorem journal_prefix_child_rows {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->owns log journal_bytes ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
frame_record child ->child_access_rows s floor child a b ->w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->child_access_rows t hp child a b.
Proof.
intros Group Ptr Own Ac St (Low & End & Al) Rows Limit Dom Byte Frame.
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds log journal_bytes Own)as(_ & _ & LogEnd).
destruct At as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s hp r ->truncate_row t hp r).
{ intros r One R;apply(truncate_row_segments s t hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros base len addr Seg (Lo & EndWord).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One log journal_bytes base len Own Seg)as Sep.
unfold segment_apart in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold child_access_rows;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qz1e96.

Module Qz1e97.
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
Import Qz1e Qzc4 Qz1bd Qz19f Qz829 Qz1dd Qz99 Qzb0 Qz96 Qza1 Qz505 Qz163 Qzd Qzf Qz827 Qz197 Qzb Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d0 Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7 Qza14.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz1e2 Qz2c1 Qz99 Qz351.
Import Qz820 Qzd6c Qz3c6 Qz96 Qz9b Qz9d.
Import Qz95 Qzdeb.
Import Qzdec Qz8a.
Import Qzc41 Qz19d Qz13b Qzdf1 Qz1a0 Qzfe Qz1b8 Qzd5 Qzded.

Import Qzdee Qzdf2 Qz1d6.
Import Qzdf3 Qz9c9.
Import alignment.
Import Qzdf4 Qz1644 Qz142d.
Definition journal_delete_call:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Theorem returning_jdel_writer_frame {F} root(start s t:state 64 F)hp log tab key n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
reached root start (function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en fin rv next,reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros M H Fit Bound J Cap T K N At Run.
destruct(jdel_publication_layout root start s t hp log ret M H Fit Bound J Cap At Run)
as[Same|(z & last & next & Site & Pub & Frame & Al & Size & G & D & B & Mem & L)];[left;exact Same|right].
destruct(returning_sequence journal_increment (Seq journal_delete_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_delete_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_delete_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),T,K in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_del)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next;refine(conj SiteEn(conj Ev(conj Frame(conj eq_refl(conj eq_refl(conj Al(conj Size(conj _(conj D(conj B Mem)))))))))).
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End Qz1e97.

Module Qz1e98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzf Qzd Qzb Qz1a0 Qz9b Qz769 Qz136 Qz96 Qzf11 Qz1b8 Qzd5 Qza12 Qz819 Qze32 Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdff Qzf20 Qz1e95 Qz1a87 Qzdee Qzd6c Qza0c Qzf63.
Import Qz1e96 Qz1e Qz1d0 Qz1dd Qz2ef Qz1e3 Qza0 Qzf60 Qzdf4 Qz1e97 Qz165b Qz165d Qz1650 Qz162b.
Import Qzd81 Qz17ca Qza0f.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Ptr:heap_ptr_at s hp.
Hypothesis Own:owns log journal_bytes.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Hypothesis T:has_word s(strlit "t")tab.
Context (floor:word 64)(a b row:table_instance).
Hypothesis Seed:child_access_rows s floor child a b.
Hypothesis Target:table_address row=tab.
Hypothesis Ready:reusable_instance_ready s hp row.
Hypothesis ApartA:apart_from(instance_segments a)row.
Hypothesis ApartB:apart_from(instance_segments b)row.
Hypothesis ApartLog:apart_from(fun p size=>p=log /\size=journal_bytes)row.
Local Lemma journal_live_limits:w2n hp<=w2n heap_limit /\w2n log+journal_bytes<=dimword 64.
Proof.
destruct Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Bounds log journal_bytes Own)as(_ & _ & Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma write_prepared_rows en last rv top count:
mapped en ->has_word en(strlit "t")tab ->w2n hp<=w2n top<=w2n heap_limit ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
((exists k v,has_word en(strlit "key")k /\has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->child_access_rows last hp child a b.
Proof.
intros Mapped Tab (Grow & Hi) G D B W E.
pose proof(journal_prefix_child_rows s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(journal_prefix_reusable_row s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite <-Target in Tab;exact(rollback_table_child_rows en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem prepared_jset_child_rows key value:has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->child_access_rows t hp child a b.
Proof.
intros Key Value Run;destruct journal_live_limits as(Fit & Bound).
destruct(returning_jset_writer_frame _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en & last & rv & top & n & At & E & Frame & _ & Tab & K & V & _ & Size & _ & G & D & B & W).
apply(rollback_rows_same_heap last t hp child a b(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
apply(write_prepared_rows en last rv top _ (path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.


End Journal.
End Qz1e98.

Module Qz1e99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzf Qzd Qzb Qz1a0 Qz9b Qz769 Qz136 Qz96 Qzf11 Qz1b8 Qzd5 Qza12 Qz819 Qze32 Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdff Qzf20 Qz1e95 Qz1a87 Qzdee Qzd6c Qza0c Qzf63.
Import Qz1e96 Qz1e Qz1d0 Qz1dd Qz2ef Qz1e3 Qza0 Qzf60 Qzdf4 Qz1e97 Qz165b Qz165d Qz1650 Qz162b.
Import Qzd81 Qz17ca Qza0f.
Import Qz1e98 Qz165a Qz1636 Qz15fd Qzf0f Qz1629.


Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log journal_bytes.
Hypothesis Reg:forall r,List.In r rows ->forall b n,instance_segments r b n ->owns b n.
Hypothesis Dir:transaction_storage_directory s tx hp log buf outer rows.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis Known:known_journal_table s tx(table_address outer)rows tab kind.
Hypothesis T:has_word s(strlit "t")tab.


End JournalEntry.
End Qz1e99.

Module Qz1e9a.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Import Qze5e Qze33 Qze5d Qz19f Qze2a Qze32.
Import Qz136 Qzf0f Qzf11 Qzf13 Qz769.
Import Qzf20 Qz1a87 Qz17c4 Qz2ef Qzf63.
Import Qzf21.
Theorem destroy_mark_child_rows {F}(start s t:state 64 F)bs tx msg fence first owns child ret:
mapped start ->reached(function_body guestFn_destroy_storage) start(function_body guestFn_htab_set)s ->
runtime_tables_owning s bs tx msg fence first owns ->frame_record child ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
nested_child_rows s child -> evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->nested_child_rows t child.
Proof.
intros M Visit Group Fr Ac St (floor & a & b & Bound & Rows) Run.
pose proof Group as(hp & os & fs & ws & Ptr & Al & Lim & Bs & Tx & Fence & Top & First & Gb & Ts & O & T & W & Gr & Unique & Bounds).
destruct(clear_storage_set_operands start s tx(proj1 M)Visit Ts)as(tab & addr & _ & Field & Tab & Key & Val).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(owned_nonwarm_set_child_rows s t bs tx msg fence first owns child hp a b transaction_fields (Build_record_table 24 52 56 32) tab addr (n2w 1) ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End Qz1e9a.

Module Qz1e9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7f8 Qz1d0 Qza0 Qza1 Qz505 Qz1dd Qzf Qzd.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Import Qzf63 Qz7f7.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>nested_child_rows u child).
Hypothesis C:code s=guest_table.
Hypothesis Leaves:forall b en last rv,
(b=set_body \/ b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->
P en ->P last.


End Rows.
End Qz1e9b.

Module Qz1e9c.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz12c Qzc4 Qzb Qzf Qzd Qz1d0 Qzdec Qzdeb Qz1608 Qz15fd Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1e Qz1611 Qz1606 Qze32 Qz834 Qz82c Qz817 Qz19f Qz9b Qz96 Qz3c6 Qz15f1 Qz2ef Qz1a0 Qz1607 Qza0 Qze35 Qzc42 Qzc45.
Import Qzdff Qz161a Qz162c Qz1629 Qz257 Qz162b Qzd8d Qzf8b Qze6c Qze03 Qzd6e Qz9af Qz1605 Qze6a.
Import Qz162d Qz162e Qz162f Qzd6c Qz281 Qz1630.
Import Qz1631 Qz1632 Qz160b Qz160a Qz22 ProtectedGlobal Qzfe.
Import Qz1633 Qz5cd Qz1dd Qz2c1.
Import Qz1634 Qz1636 Qz1635 Qz819 Qz1e3.

Import Qz1638 Qz1639.
Import Qz163a.

Import Qz848 Qz1bd.

Import Qz163d Qz209.

Import Qz1651.

Import Qz1652 Qz1653.

Import Qz1637 Qz163c Qz1654 Qz1655 Qz163b.


Import Qz1657 Qz1650 Qz163e Qzf20 Qz89e Qza0c.
Import Qz1797 Qz164f Qz164a Qz1798.
Import Parameters.
Import Qz1799 Qz15ea Qz1612 Qz15f2 Qz162b Qz1629 Qz179a Qzd81 Qz822 Qz846 Qz257.
Import Qz179b Qzdf3.
Import Qz179c.
Import Qz1620 Qz17a1 Qz17a3 Qz17a4 Qz17a5 Qz17a7 Qz162a Qz17a9.
Import Qzb1b Qzd6e.
Import Qz17aa Qz17b4 Qz17b5 Qz161c Qz161d Qz161e.
Import Qz432 Qz1624 Qz1622 Qz17b6 Qz1628 Qzc8c Qz15.
Import Qzdee Qz162c Qz17c2 Qzdf4 Qz1636.
Import Qz17c3 Qz17c6 Qz17c8 Qz17c9 Qz17ca Qz123c.
Import Qz1e97 Qze00 Qza1.
Theorem external_jdel_directory {F}(s t:state 64 F)tx hp log buf outer rows n tab addr ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_storage_directory s tx hp log buf outer rows ->rollback_history_at s tx hp log outer rows n ->
has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
known_journal_table s tx(table_address outer)rows tab hp ->external_rollback_target s tx hp log outer rows ->
ordered_journal_updates(function_body guestFn_jdel)s log ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\(c=n \/w2n c=w2n n+1) /\transaction_storage_directory t tx top log buf outer rows /\rollback_history_at t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K Good(r & Target & Ready & Apart)U Run.
unfold has_word in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & BE & _).
destruct(returning_jdel_writer_frame _ s s t hp log (table_address r) addr n ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T K (proj1 Hist)(reached_root _ _)Run)
as[Same|(en & fin & rv & next & At & Ev & Exit & Te & Ke & Al & Size & G & Dom & Byte & Mem)].
- pose proof(f_equal snd Same:globals t=globals s)as Names;pose proof(f_equal fst Same:memory t=memory s)as Memory.
assert(Final:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names;exact H).
assert(Dt:transaction_storage_directory t tx hp log buf outer rows).
{ apply(transaction_storage_directory_frame s t tx hp hp log buf outer rows D End Final(proj1(proj2(proj2(proj2 D)))) ltac:(lia));[intros;rewrite Names;reflexivity|exact Domain|exact BE|intros;rewrite Memory;reflexivity]. }
destruct(external_journal_history true s t tx hp hp log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Final ltac:(intros;rewrite Memory;reflexivity))as(c & Choice & Last).
exists hp,c;exact(conj(N.le_refl _) (conj Choice(conj Dt Last))).
- destruct(journal_prefix_directory s en tx hp next log buf outer rows (n+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:reusable_instance_ready en next r).
{ refine(journal_prefix_reusable_row s en hp next log r Ready _ (proj1 Size) Dom Byte Mem).
intros b len d k Own Seg;exact(Apart b len d k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(external_rollback_table en fin tx next log buf outer rows rv Dir Tx ltac:(lia) Low ltac:(lia) Me (ex_intro _ r(conj Te(conj Re Apart)))(or_intror Ev))as(top & Grow & Done & _).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal (@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(runtime_delete_writes en fin r next rv Re (proj1 Me)Te Ev).
intros(b & len & Seg & L & R);pose proof(Apart tx 72 b len (or_introl(or_introl(conj eq_refl eq_refl)))Seg)as Gap;unfold segment_apart in Gap;unfold contained_word in Cell;lia. }
destruct(external_journal_history true s t tx hp top log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
exists top,c;split;[lia|exact(conj Choice(conj Dt Last))].
Qed.
End Qz1e9c.

Module Qz1e9d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qz12c Qzc4 Qzb Qzf Qzd Qz1d0 Qzdec Qzdeb Qz1608 Qz15fd Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1e Qz1611 Qz1606 Qze32 Qz834 Qz82c Qz817 Qz19f Qz9b Qz96 Qz3c6 Qz15f1 Qz2ef Qz1a0 Qz1607 Qza0 Qze35 Qzc42 Qzc45.
Import Qzdff Qz161a Qz162c Qz1629 Qz257 Qz162b Qzd8d Qzf8b Qze6c Qze03 Qzd6e Qz9af Qz1605 Qze6a.
Import Qz162d Qz162e Qz162f Qzd6c Qz281 Qz1630.
Import Qz1631 Qz1632 Qz160b Qz160a Qz22 ProtectedGlobal Qzfe.
Import Qz1633 Qz5cd Qz1dd Qz2c1.
Import Qz1634 Qz1636 Qz1635 Qz819 Qz1e3.

Import Qz1638 Qz1639.
Import Qz163a.

Import Qz848 Qz1bd.

Import Qz163d Qz209.

Import Qz1651.

Import Qz1652 Qz1653.

Import Qz1637 Qz163c Qz1654 Qz1655 Qz163b.


Import Qz1657 Qz1650 Qz163e Qzf20 Qz89e Qza0c.
Import Qz1797 Qz164f Qz164a Qz1798.
Import Parameters.
Import Qz1799 Qz15ea Qz1612 Qz15f2 Qz162b Qz1629 Qz179a Qzd81 Qz822 Qz846 Qz257.
Import Qz179b Qzdf3.
Import Qz179c.
Import Qz1620 Qz17a1 Qz17a3 Qz17a4 Qz17a5 Qz17a7 Qz162a Qz17a9.
Import Qzb1b Qzd6e.
Import Qz17aa Qz17b4 Qz17b5 Qz161c Qz161d Qz161e.
Import Qz432 Qz1624 Qz1622 Qz17b6 Qz1628 Qzc8c Qz15.
Import Qzdee Qz162c Qz17c2 Qzdf4 Qz1636.
Import Qz17c3 Qz17c6 Qz17c8 Qz17c9 Qz17ca Qz123c.
Import Qz1e97 Qze00 Qza1.
Import Qz17cb Qz1e9c Qz165a Qz1640 Qz163f.
Import Qz1d6.
Import list.

Lemma reached_journal_argument_words {F}(deleting:bool)(start s:state 64 F):
let body:=if deleting then function_body guestFn_jdel else function_body guestFn_jset in
code start=guest_table ->reached Qz15.entry_call start body s ->
exists tab key,has_word s(strlit "t")tab /\has_word s(strlit "key")key /\
(deleting=false ->exists val,has_word s(strlit "value")val).
Proof.
intros body C At.
assert(Kind:body=function_body guestFn_jset \/body=function_body guestFn_jdel)by(destruct deleting;auto).
destruct(reached_journal_target_origin start s body C Kind At)
as(k & f & x & xs & caller & ls & rt & Path & N & _ & (vs & Args & Lookup & Tick) & ->).
unfold journal_name in N;apply Bool.orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Path)in Lookup.
- assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as Ebody Els Ert;subst ls|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? V Rest3];subst.
inversion Rest3;subst.
destruct(shaped_one a(eq_sym A))as(tab & ->).
destruct(shaped_one b(eq_sym B))as(key & ->).
destruct(shaped_one c(eq_sym V))as(value & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|intro;exists value;reflexivity]].
- assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as BodyEq Els Ert;subst ls|discriminate Lookup].
assert(Del:deleting=true)by(destruct deleting;[reflexivity|discriminate BodyEq]).
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2;subst.
destruct(shaped_one a(eq_sym A))as(tab & ->).
destruct(shaped_one b(eq_sym B))as(key & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|discriminate]].
Qed.
End Qz1e9d.

Module Qz1e9e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdba Qzd71 Qz12c Qz3c6.

Import Qz15f2.
Import Qze24 Qze32 Qz15fc Qz834 Qz82c.
Import Qz15fd Qzf26 Qze35 Qz1610 Qz1606 Qz817 Qze33 Qz15f5.
Import Qz1611 Qz1607 Qze6a Qz1605 Qz7f5 Qz2ef.
Import Qz123c Qzd8d.
Import Qz1613 Qz1612 Qz1614.
Import Qzb1 Qz2c1 Qz161c.
Import Qz161e Qz161d.

Import Qz161f.
Import Qz1620 Qz1624 Qz1623 Qz1622 Qzc8c Qz306 Qz309 Qz248 Qz633 Qz432 Qz15.
Import Qz1629 Qz162a.
Import Qz162b Qzf8b Qzd6e Qz257 Qz9af.
Import Qz162c Qz157c Qzdf8 Qzc7.
Import Qzf20 Qz136f Qzd7f Qzd7b Qz84d.

Import Qz1636 Qz848 Qzecc Qzd80 Qzd6c Qz1bd Qz89e.

Import Qz163f Qz163e Qz30f.

Import Qz1650 Qz1640 Qz10bb Qz17be Qz342 Qz1d6.
Import Qz164f Qz1639 Qz164a Qzdee Qz281 Qzdec.
Lemma journal_set_table_argument {F}(s:state 64 F)f x xs ls rt:
code s=guest_table ->journal_name f=true ->Qz1d0.entry_call s f(x::xs)(function_body guestFn_jset)ls rt ->
f=strlit "jset" /\exists tab,has_word(set_locals ls(dec_clock s))(strlit "t")tab /\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as <-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool eqn:G in Lookup;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in G as(_ & Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(shaped_one v(eq_sym Sh))as(tab & ->);split;[reflexivity|exists tab;destruct tail as[|a [|b rest]];split;congruence || reflexivity].
- assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;discriminate Lookup.
Qed.
End Qz1e9e.

Module Qz1e9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import Qzf Qzd Qzb Qz1a0 Qz9b Qz769 Qz136 Qz96 Qzf11 Qz1b8 Qzd5 Qza12 Qz819 Qze32 Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdff Qzf20 Qz1e95 Qz1a87 Qzdee Qzd6c Qza0c Qzf63.
Import Qz1e96 Qz1e Qz1d0 Qz1dd Qz2ef Qza0 Qzf60 Qzdf4 Qz1e97 Qz165b Qz165d Qz1650 Qz162b.
Import Qzd81 Qz17ca Qza0f.
Import Qz1e98 Qz165a Qz1636 Qz15fd Qzf0f Qz1629.
Import Qz1e99 Qz15 Qz1e9d.
Import Qz163f Qz822 Qz1e3 Qz1640 Qz1e9e Qz17b6 Qz1630.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[journal_table_field off;key;value]).
End Qz1e9f.

Module Qz1ea0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdee Qzd6c Qzdba Qzd71 Qz12c Qz3c6.

Import Qz15f2.
Import Qze24 Qze32 Qz15fc Qz834 Qz82c.
Import Qz15fd Qzf26 Qze35 Qz1610 Qz1606 Qz817 Qze33 Qz15f5.
Import Qz1611 Qz1607 Qze6a Qz1605 Qz7f5 Qz2ef.
Import Qz123c Qzd8d.
Import Qz1613 Qz1612 Qz1614.
Import Qzb1 Qz2c1 Qz161c.
Import Qz161e Qz161d.

Import Qz161f.
Import Qz1620 Qz1624 Qz1623 Qz1622 Qzc8c Qz306 Qz309 Qz248 Qz633 Qz432 Qz15.
Import Qz1629 Qz162a.
Import Qz162b Qzf8b Qzd6e.
Import Qz162c Qz1b8 Qz1726.
Import Qz17c2 Qz17bf Qz17c4 Qz1630 Qz505 Qz7f8 Qza1 Qzf20 Qz9af Qz84f Qz257.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Import Qz164a Qz163d Qz17c6 Qz17c1 Qz17be Qz164f Qz17c0 Qz1639 Qz1652 Qz1608 Qz162f Qz1650 Qz1657.
Import Qz1e93 Qz1e99 Qz1e9a Qz1e95 Qzf63 Qzf11 Qz769 Qz136.
Import Qz1e9b Qz1e3 Qz15.
Import alignment.
Import Qz17aa Qz1607 Qz162c Qz1163 Qz1a87.
Import Qz22 Qz209 Qze0d Qz1e9f Qz163f Qz1ba Qz8a Qz2fc Qz1252 Qzb0.
Import lemmas.
Definition code_slice_set:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition code_slice_stores:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code")))
(Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))code_slice_set).
Definition code_slice_install:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]code_slice_stores.
Local Lemma scalar_descriptor_store {F}(s t:state 64 F) de ve addr word:
eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(store_scalar_other s t de ve addr (panSem.Word word) D V E)as W.
destruct(store_step de ve s t None E)as[(X & _)|(_ & d & v & m & _ & _ & _ & ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End Qz1ea0.

Module Qz1ea1.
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
Import extra.
Import Qz11 Qz424 Qz422 Qz648 Qz428 Qz647 Qz426 Qz3c6 Qz17c2 Qza12 Qza0c Qzdff Qze32 Qze6a Qz769.
Import Qz101.
Definition set_code_updates:=match function_body guestFn_set_code with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End Qz1ea1.

Module Qz1ea2.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition code_cache_guard:exp 64:=Cmp Equal (Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition code_account_updates:=match set_code_updates with Seq _ (DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End Qz1ea2.

Module Qz1ea3.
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
Import extra.
Import Qz10b5 Qz1ba.

Definition set_code_account_tail:prog 64:=Seq
(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")])
(Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h")))
(Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End Qz1ea3.

Module Qz1ea4.
Import Base Classical.
Import words alignment.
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
Import extra.
Import Qz10b5 Qz1ba.

Import Qz1ea3 Qz1194 Qzdfe Qz1ea0 Qza0 Qz314.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem placed_code_account_high {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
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
destruct(Qz1ea0.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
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

Theorem placed_code_account {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Al Fit Hash Run;destruct(placed_code_account_high s t hp hash ret M HP Al Fit Hash Run)
as(en & fin & v & At & Key & A & Heap & Names & E & Last & _).
exists en,fin,v;auto 12.
Qed.

Import Qz79e Qz463 Qz248 Qz464.
End Qz1ea4.

Module Qz1ea5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdee Qzd6c Qzdba Qzd71 Qz12c Qz3c6.

Import Qz15f2.
Import Qze24 Qze32 Qz15fc Qz834 Qz82c.
Import Qz15fd Qzf26 Qze35 Qz1610 Qz1606 Qz817 Qze33 Qz15f5.
Import Qz1611 Qz1607 Qze6a Qz1605 Qz7f5 Qz2ef.
Import Qz123c Qzd8d.
Import Qz1613 Qz1612 Qz1614.
Import Qzb1 Qz2c1 Qz161c.
Import Qz161e Qz161d.

Import Qz161f.
Import Qz1620 Qz1624 Qz1623 Qz1622 Qzc8c Qz306 Qz309 Qz248 Qz633 Qz432 Qz15.
Import Qz1629 Qz162a.
Import Qz162b Qzf8b Qzd6e.
Import Qz162c Qz1b8 Qz1726.
Import Qz17c2 Qz17bf Qz17c4 Qz1630 Qz505 Qz7f8 Qza1 Qzf20 Qz9af Qz84f Qz257.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Import Qz164a Qz163d Qz17c6 Qz17c1 Qz17be Qz164f Qz17c0 Qz1639 Qz1652 Qz1608 Qz162f Qz1650 Qz1657.
Import Qz1e93 Qz1e99 Qz1e9a Qz1e95 Qzf63 Qzf11 Qz769 Qz136.
Import Qz1e9b Qz1e3 Qz15.
Import alignment.
Import Qz17aa Qz1607 Qz162c Qz1163 Qz1a87.
Import Qz22 Qz209 Qze0d Qz1e9f Qz163f Qz1ba Qz8a Qz2fc Qz1252 Qzb0.
Import lemmas.
Import Qz1ea0 Qz1e2 Qz1e9e Qz1640 Qz822 Qzdfe Qz186a Qza0.
Theorem placed_code_slice_high {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin /\forall a,w2n heap_limit<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root code_slice_install s)as At.
destruct(normal_bind _ _ _ _ _ s t Run)as(args & p & ls & sh & val & z & last & Args & Look & Al & Stores & ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(normal_bind_clock _ _ _ _ _ s _ Run)).
assert(Ent:Qz1d0.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 16) val (proj1 Ms) eq_refl Al)as(base & P & Size & Hi & -> & Mem & G)end.
change(heap_ptr_at s base)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;specialize(Size Fit);change(w2n hp+16<=w2n(heap_next hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in * end.
assert(Sl:has_word b(strlit "sl")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:has_word b(strlit "code")codeptr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:has_word b(strlit "code_len")n)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(seq_done _ _ _ _ Stores)as(u & S0 & Tail);destruct(seq_done _ _ _ _ Tail)as(v & S8 & Put).
destruct(Qz1ea0.scalar_descriptor_store b u (Var Local(strlit "sl"))(Var Local(strlit "code")) hp codeptr Sl Cb S0)as(Lu & Gu & W0).
assert(Su:has_word u(strlit "sl")hp)by(unfold has_word;rewrite Lu;exact Sl).
assert(Nu:has_word u(strlit "code_len")n)by(unfold has_word;rewrite Lu;exact Nb).
destruct(Qz1ea0.scalar_descriptor_store u v (increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(increment_eval _ _ _ _ Su) Nu S8)as(Lv & Gv & W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:heap_ptr_at v(heap_next hp(n2w 16)))by(unfold heap_ptr_at;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qz209.reached_domain _ _ _ _ Visit)as D.
pose proof(Qze0d.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n heap_limit)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Hi;lia);change(w2n heap_limit)with scratchStart in Hi;lia]. }
destruct(returning_local_call v last None _ _ Put)as(pc & env & rt & value & fin & EntJ & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(path_code _ _ (proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs & Av & Lk & _);pose proof(mapped_body v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(journal_set_table_argument v (strlit "jset")(journal_table_field 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_ & tab & Tab & Tv).
assert(Hv:has_word v(strlit "h")hash).
{ unfold has_word;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:has_word v(strlit "sl")hp)by(unfold has_word;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as <-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as <- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(loaded_journal_slot v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj (proj2 Slot)(conj _(conj _ (conj Body (conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply aligned_heap_next|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with |- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.

Theorem placed_code_slice {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(placed_code_slice_high s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)
as(en & fin & v & tab & V & T & K & N & Slot & Heap & Names & E & Last & _).
exists en,fin,v,tab;auto 12.
Qed.
End Qz1ea5.

Module Qz1ea6.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1ea2 Qz1ea4 Qz1ea5 Qzdfe Qza0 Qz12c Qz314 Qzb Qz2ef Qz9b Qz1a0 Qz96 Qz1ea3.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem placed_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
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
destruct(placed_code_slice s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(intros k [<-|[<-|[]]];apply G;discriminate) Ps) Ev). }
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
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(placed_code_account c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Pc) Exec).
Qed.
End Updates.
End Qz1ea6.

Module Qz1ea7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qzfc9 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzf12 Qz7f5 Qzd81 Qz17d9 Qza1 Qza0 Qz1265 Qzf Qz1d0 Qzd8d Qza0f Qz1dd.
Import lemmas.
Import Qz1a0e Qzd7b Qzc45 Qz1bd Qz848 Qz89e Qz163e Qze93 Qz49e Qz49f Qz125c.

Import Qz1cae Qz306 Qz309 Qz463 Qz30c Qz30a Qz30f Qz1857 Qz5d8 Qz633 Qz432 Qz1ee Qz248 Qz459 Qz464 Qz1248 Qz1029 Qz2ef Qz1e3 Qz1d0.

Import Qz1e8d Qz18bb Qz988 Qzdee Qzd6c Qz1901 Qzd77 Qz96 Qz190f Qz190a Qzd80 Qz12c Qz505 Qzd7d Qz81c Qzf20.

Import Qz1e92 Qz1e91 Qz1a7b Qz1ea6 Qz1ea1 Qzdfe Qz1e8f Qz1e8a.
Local Abbreviation publish:=(function_body guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:check_marks [] publish=true /\writes_other_heap publish=true /\
excludes_site mem_init_mark after_memory_init publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition publication_registration {F}(en:state 64 F)written second tx dst key:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
linked_transaction_target en dst /\owned_query 32 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.




Import Qz1e8e Qz1dc7 Qza0 Qz1e7a.
End Qz1ea7.

Module Qz1ea8.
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
Import extra.
Import Qz11 Qz424 Qz422 Qz648 Qz428 Qz647 Qz426 Qz3c6 Qz17c2 Qza12 Qza0c Qzdff Qze32 Qze6a Qz769.
Import Qz101.
Import Qz1ea1 Qza0 Qz13fc.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Lemma keccak_preserves_separate_cell {F} (s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad D L As Ap ltac:(lia) ltac:(lia) Fit E (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.

Theorem placed_code_hash_separate {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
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

Theorem placed_code_hash {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qza0.state_frame t=Qza0.state_frame fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(placed_code_hash_separate s t hp n st pad frontier ret M HP Max Narg Layout Run)
as(en & fin & Hit & Hash & Len & Names & Ptr & Room & Keys & Dom & Byte & Mem & Updates & Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _ (conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End Qz1ea8.

Module Qz1ea9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzd Qzf Qz1d0 Qz248 Qz9b Qz428 Qz45e Qz15 Qz1e3 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz459 Qz45d Qz428 Qz45f Qza Qz5ef Qz45c.
Import Qz469 Qz7cd Qz7ca Qzaf Qz7ad Qz5d5 Qz464.
Local Definition code_mark(p:prog 64):=match p with
|DecCall k _ f _ (Seq (panLang.Call _ name _) _)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256")
|_=>false end.
Example early_set_code_exclusion:forallb(excluded_entry code_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_set_code {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site code_mark early_calls a=true ->code_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_set_code_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
code_mark p=true ->reached Qz15.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_set_code first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_set_code sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_set_code sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.


Corollary reached_set_code_workspace {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz15.entry_call s(function_body guestFn_set_code)u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof. intros M B Site;exact(source_set_code_workspace s u (function_body guestFn_set_code) M B eq_refl Site). Qed.
End Qz1ea9.

Module Qz1eaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import Qz1ca2 Qzdfe Qz1e8a Qz1e8e Qz795 Qz87b.

Import Qz1ea7 Qz1ea1 Qz1ea8 Qz1ea9 Qz428 Qz45e Qz45d Qz5ef Qz45c.
Local Abbreviation code_body:=(function_body guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(excluded_entry raises_evm code_member)(functions guestAst)=true /\excludes_site raises_evm code_member code_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1eaa.

Module Qz1eab.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e7a Qz1e8a Qzefb Qz2ef Qz1e Qz1d0 Qz1dd Qz1e3 Qz30f Qz785 Qz1248 Qz1974 Qza1 Qza0 Qz505 Qza2 Qz78f Qz483 Qz125c Qzb Qzf Qzd Qz256 Qz1029.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only invariant_check bodyof.

Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition query_call_invariant (allow:funname->bool):=
forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->calls_here site f xs ->
Qz1d0.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->P t.
Theorem reflected_query_invariant depth:
mapped en ->(forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
query_call_invariant terminal_query ->query_call_invariant(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(next_query depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id;rewrite <-Id in Desc.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in *;assert(Me:mapped e)by exact Mu.
refine(mapped_lexical_check b e P pure_statement(query_check depth)Me (fun x y _=>Same x y) _ _ Desc o t
(Same u e eq_refl eq_refl eq_refl Inv) Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound site Check x z r(lreach_code _ _ _ _ (proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow (reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Path))
Call Enter Live Run Flow).
Qed.
End Query.
End Qz1eab.

Module Qz1eac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dec Qz1e2d Qz1dac Qz1dab Qzc42 Qz819 Qza0c Qz96 Qzb Qz2c1 Qz9b Qz12c Qza12 Qz1d0 Qz1dd Qz15 Qz1e Qz85c Qz1dc8 Qz1248 Qz1029 Qz7a5 Qz7a6 Qz1da9 Qz483 Qzf Qzd.
Import Qz1a0 Qz30f Qz1dc7 Qzd8d Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma framed_pair_array_end {F}(s t:state 64 F) written second hp tab:
authorization_tables s written second ->heap_ptr_at s hp ->w2n written<=w2n second ->
(tab=written \/tab=second) ->
(forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros(h & a & d & H & A & Cap & G) P Order Which Keep.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(table_address r)+88<=w2n h).
{ intros r I;exact(proj2(instance_span s h r (table_address r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab /\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _ (or_introl eq_refl))|exact(Span _ (or_intror(or_introl eq_refl)))]. }
apply authorization_array_end_frame;unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem recovery_preserves_array_end {F}(start parent gate:state 64 F)site xs written second tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->calls_here site(strlit "recover_authority")xs ->
w2n written<=w2n second ->(tab=written \/tab=second) ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz1d0.entry_call u(strlit "recover_authority")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp & a & d & Ptr & _).
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which
(recovery_cells_at_gate start parent gate site xs written second M Base Root Pre W Zero Here
u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.

Import Qz1e86 Qz1de6 Qz1de8 Qz1e00 Qz1974 Qz785 Qz1248 Qz505 Qza1 Qza0 Qza2 Qz1e01 Qz1cae Qz78f.

Theorem selected_key_after_recovery {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->
lreach selection_test before site u ->calls_here site f xs ->authorization_tables u written second ->
Qz1d0.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end before tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Eq Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(mapped_lexical_check selection_test before P pure_statement selector_writer Mb (fun x y _=>Same x y) _ _ selector_end_quote
None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mb) Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path (Rows & End) Ent E Good.
unfold selector_writer in Write;apply existsb_exists in Write as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+ pose proof(join_lexical_paths _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite <-End;exact(recovery_preserves_array_end start parent gate q xs written second tab M Base Root Pre W Zero Here
Order Which x b ls rt o z Full Rows Ent E Good)].
exact(recovery_pair_invocation _ gate q xs written second Mg (eq_trans(path_base_address _ _ _ _ Gate)Base)Order
(recovery_cells_at_gate start parent gate q xs written second M Base Root Pre W Zero Here) x b ls rt o z Full Rows Ent E Good).
+ assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' & Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final & End);exact(conj Final(selected_key_above_arrays before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End Qz1eac.

Module Qz1ead.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dec Qz1dac Qz1dab Qzc42 Qz1a0 Qz30f Qz1d0 Qz1dd Qzd Qzf Qz1dc7 Qz1e Qz1248 Qz1029 Qz1e0a Qz1e04 Qz125c Qz2ef Qzf0f Qz145a Qza12 Qzd75 Qzd8d Qza0c Qz819 Qz5bd Qz483 Qz186a Qz1974 Qz85c Qzb Qz1e3 Qza0f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma fixed_row_end {F}(s t:state 64 F) hp top r:
instance_ready s hp r ->instance_ready t top r ->
authorization_array_end t(table_address r)=authorization_array_end s(table_address r).
Proof.
intros R T;unfold authorization_array_end;rewrite(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ R)),
(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ T));reflexivity.
Qed.

Theorem warm_keeps_array_end {F}(parent gate:state 64 F)written second site xs tab:
mapped parent ->lreach deleg_body parent after_set_for gate ->warm_registration parent ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->(tab=written \/tab=second) ->
calls_here site(strlit "warm_address")xs ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz1d0.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp & a & d & H & A & Cap & G)Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id.
change(b=function_body guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct(Reg site u xs _ ls rt At Here Ent)as(h & child & warm & Ptr & Max & Ev & Slot & Ready & Peers).
change(heap_ptr_at u h)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(warm_fixed_peers e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge
(Peers gate written second a d Prefix Path W S G) E Good)as(top & Pt & Al & Size & New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
Qed.

Import SourceSemantics Parameters.
Import Qz15 Qz1eac Qz1e01 Qz1e00 Qz7a5 Qz7a6.
Theorem selected_key_after_warming {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site xs u b ls rt o t,
lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->authorization_tables u written second ->
Qz1d0.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(selected_key_after_recovery start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t [->| ->] At Here Rows Ent E Good.
- exact(warm_keeps_array_end parent gate written second site xs tab (path_mapped _ _ _ _ M Root) Pre Reg W S Which Here
u b ls rt o t (join_lexical_paths _ _ _ _ _ _ Select At) Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End Qz1ead.

Module Qz1eae.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz785 Qz489 Qz5cd Qz343 Qz1d0 Qz1dd Qz30f Qz487 Qza1 Qzf Qz1029 Qzbf Qz483 Qz488.


Open Scope N_scope.
Import Qz1248 Qz1e Qz2ef Qz1e3 Qze0d.
Local Opaque evaluate guest_table.


Import Qz1e87.
Theorem mapped_setter_prefix {F} root(start:state 64 F)(P:state 64 F->Prop) mark leaf allow:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.Qz1248.preserves_lexical_phrase root start P q) ->
(forall q f xs,mark q=false ->allow f=true ->calls_here q f xs ->preserves_lexical_invocation root start P q f xs) ->
before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(lreach_reached _ _ _ _ Path)as Re.
apply(Get t (path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(before_setter_sound mark leaf allow root start Lift Same _ _ root Check start q t (lr0 _ _) (Pack start M eq_refl Init) Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At (Get x Mx B Live) E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))
(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At (Get x Mx B Live) En E Flow).
Qed.
End Qz1eae.

Module Qz1eaf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.
Lemma query_leaf_array_end {F}(s t:state 64 F) f args body ls rt r written second tab:
mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->terminal_query f=true ->
Qz1d0.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros M Order Which Leaf Enter (Sets & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *.
pose proof Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame s e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,instance_group t top (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
authorization_array_end t tab=authorization_array_end s tab).
{ intros top New;destruct Which as[->| ->].
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))). }
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 M)Run)as Data.
apply authorization_array_end_frame;unfold gas_cell;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+ refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(empty_account_preserves_older e t hp rv M H Cap Run c ltac:(lia)).
+ change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_acct_empty) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
destruct(setter_fixed_peers s t args _ ls rt r written second hp a d M Order H A Cap G Enter (Sets e (reached_root _ _)) Run Good)
as(top & _ & _ & _ & New);exact(Fixed top New).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
* destruct(code_fixed_peers e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)
as(top & _ & _ & _ & New);exact(Fixed top New).
* change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_get_code) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r (reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.

Import Qz1e8a.
Theorem query_body_array_end {F} root(en t:state 64 F) written second tab depth r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->
invariant_check pure_statement(query_check depth)root=true ->query_layouts root en written second ->
authorization_tables en written second ->evaluate(root,en)=(r,t) ->finish_or_error r ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end en tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:query_call_invariant root en P terminal_query).
{ intros q f xs u b ls rt o z Leaf At Here Ent (Rows & End) E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
assert(Sub:query_layouts b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets & Codes & Witness);split;[|split].
- intros x X;exact(Sets _ (reached_trans _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(reached_trans _ _ _ _ _ _ V X)). }
split;[exact(query_leaf_pair u z f xs b ls rt o written second Mu (eq_trans(path_base_address _ _ _ _ At)Base)
Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(query_leaf_array_end u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(mapped_lexical_check root en P pure_statement(query_check depth) M (fun x y _=>Same x y) _ _ Check r t
(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 M)Path) E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(reflected_query_invariant root en P depth M Same Leaves q f xs x b ls rt o z Allow
(lreach_reached _ _ _ _ Path) Here Ent Live E Flow).
Qed.

Example validate_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1e00 Qz1e8b Qz993 Qz377 Qz98a Qzaf.
Theorem registered_selected_key_bound {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall site xs u b ls rt,lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->
Qz1d0.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
registered_query_body b(set_locals ls(dec_clock u))written second) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(selected_key_after_warming start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select
Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Select Path))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ U)Ent)as Id.
pose proof(query_gate_layout start parent gate _ written second (strlit "validate_authorization_checks") b M Base Root Constants Arena Pre W V
ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity) Id
(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=function_body guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(query_body_array_end _ (set_locals ls(dec_clock u)) t written second tab 5 o (path_mapped _ _ _ _ M U)
(eq_trans(path_base_address _ _ _ _ U)Base) Order Which validate_end_quote Layout
(pair_same_data u _ written second Order eq_refl eq_refl eq_refl Rows) E Good).
Qed.
End Qz1eaf.

Module Qz1eb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.

Import Qz1de7 Qz1eac Qz1dec.
Theorem fee_preserves_array_end {F}(en gate:state 64 F) ev written second tab site f xs:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach deleg_body en after_set_for gate ->
w2n written<=w2n second ->(tab=written \/tab=second) ->fee_entry f=true ->
forall u b ls rt r t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz1d0.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 M) delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(allowed_callee _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(run_keeps_key _ _ charge_heap_check (_,set_locals ls(dec_clock u)) C Stable _ _ Run)as HPtr.
pose proof Pair as(hp & a & d & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i [64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite frame_slot_offset in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(separated_fee_writes u f xs b ls rt ev cell C (eq_trans G Ev) Away Fee Enter)as Safe.
exact(run_memory_cell b (set_locals ls(dec_clock u)) cell C Safe (_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter) _ _ Run). }
split;[exact(authorization_tables_frame u t written second hp hp Pair Ptr Top Al ltac:(lia) D B Keep Order)|
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End Qz1eb0.

Module Qz1eb1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.
Example account_exists_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem written_prefix_array_end {F}(start parent gate chosen u:state 64 F) ev written second site (key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
lreach after_set_for gate valid_authority_body chosen ->w2n written<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->
lreach valid_authority_body chosen site u ->inserts_into(strlit "written")site=true ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall q xs x b ls rt,lreach valid_authority_body chosen q x ->calls_here q(strlit "account_exists")xs ->
Qz1d0.entry_call x(strlit "account_exists")xs b ls rt ->registered_query_body b(set_locals ls(dec_clock x))written second) ->
authorization_tables u written second /\authorization_array_end u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate (lreach_reached _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x written<=w2n key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
assert(Keep:authorization_array_end y written=authorization_array_end x written).
{ apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(mapped_setter_prefix valid_authority_body chosen P (inserts_into(strlit "written")) pure_statement before_written_writer
Mc (fun x y _=>Same x y) _ _ (proj1 authority_setter_prefixes) site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mc)Path) E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path (Rows & End) Ent E Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Suffix Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(fee_entry f)eqn:Fee.
+ destruct(fee_preserves_array_end parent gate ev written second written q f xs (path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz & Keep);split;[exact Pz|now rewrite Keep].
+ destruct(arithmetic_reader 8 f)eqn:Read.
* destruct Ent as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z o (proj1 Mx)E)D B(conj Rows End)).
* assert(Name:f=strlit "account_exists").
{ unfold before_written_writer in Ok;apply existsb_exists in Ok as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _ (proj1 Mx)Ent)as Id.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Full) Here Ent _ _ (reached_root _ _))as V.
pose proof(query_gate_layout start parent gate _ written second (strlit "account_exists") b M Base Root Constants Arena Prefix W V
ltac:(vm_compute;reflexivity) Id (Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=function_body guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(query_body_array_end _ (set_locals ls(dec_clock x)) z written second written 5 o Mx (eq_trans(path_base_address _ _ _ _ ToX)Base)
Order (or_introl eq_refl) account_exists_end_quote Layout (pair_same_data x _ written second Order eq_refl eq_refl eq_refl Rows) E Good)
as(Pz & Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End Qz1eb1.

Module Qz1eb2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e79 Qz1dad Qz18fb Qz969 Qze93 Qz4a1 Qz192f Qz483 Qzefb Qz30a Qz432.
Import Qz1e7a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz87b Qz1eab Qz1dec Qz1eac Qz1ead.

Import Qz1eae Qz1eaf Qz1e00 Qz1e87 Qz1eb0 Qz1e8b Qz993 Qz377 Qz98a Qzaf.

Import Qz1e01 Qz1de3 Qz1eb1.
Lemma valid_authority_paths {F} root(gate before chosen:state 64 F) key:
lreach root gate selection_site before ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
lreach root gate selection_test before /\lreach root gate valid_authority_body chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_ & _ & _ & _ & Shape & _);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen valid_authority_guard=Some(ValWord(n2w 1))).
{ cbn[valid_authority_guard eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.

Definition loop_query_registration {F}(gate:state 64 F) written second:=
forall q f xs u b ls rt,lreach after_set_for gate q u ->account_query f=true ->calls_here q f xs ->
Qz1d0.entry_call u f xs b ls rt ->registered_query_body b(set_locals ls(dec_clock u))written second.
End Qz1eb2.

Module Qz1eb3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1e2d Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e7b Qz1e7a Qz1e8a Qz1e2f Qz1e2e Qz1dad Qzefb Qz377 Qz993 Qz98a Qzaf Qz5d6 Qz5d4 Qz1e79.
Import Qz1e8b Qz1e8f Qz1e8e Qz1eaa Qz1ea7 Qz1ea1 Qz1ca0 Qz1eb2 Qz1deb Qz7f2.
Definition query_evidence F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition lookup_evidence F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition account_query_with {F}(query:query_evidence F) root(gate:state 64 F)site f xs written second:=
forall u b ls rt,lreach root gate site u ->Qz1d0.entry_call u f xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
query b e written second.

Definition reached_account_query_layouts {F}:=account_query_with (@registered_query_body F).

Local Opaque arithmetic_reader arithmetic_read_only invariant_check guestAst guest_table.
Lemma checked_account_query f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f.
pose proof query_checks as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.

Definition mutation_guard F:=state 64 F ->word 64 ->Prop ->Prop.
Definition direct_mutation {F}:mutation_guard F:=fun _ _ claim=>claim.
Definition nonce_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz1d0.entry_call u(strlit "increment_nonce")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).

Definition publication_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz1d0.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e set_code_updates v ->has_word v(strlit "h")hash ->
reached set_code_updates v(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->guard x written(publication_registration x written second tx tab hash)) /\
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).





Lemma remaining_writer_name f:authorization_writer f=true ->fee_entry f=false ->account_query f=false ->
f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->
bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold authorization_writer in W;apply existsb_exists in W as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.

Definition writer_inputs_with {F}(guard:mutation_guard F)(lookup:lookup_evidence F)(query:query_evidence F)(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code") then lookup after_set_for gate site xs written second
else if bool_decide(f=strlit "htab_set") then True
else if bool_decide(f=strlit "recover_authority") then True
else if account_query f then account_query_with query after_set_for gate site f xs written second
else if bool_decide(f=strlit "increment_nonce") then nonce_with guard query after_set_for gate site xs written second
else publication_with guard query after_set_for gate site xs written second.




Example no_loop_get_account:allcalls(strlit "get_account")after_set_for=[].
Proof. vm_compute;reflexivity. Qed.
End Qz1eb3.

Module Qz1eb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2be Qz257 Qz248 Qz342 Qz5d5 Qz9af Qz9b0 Qz1e Qz1dd Qz1d0 Qz1e3 Qz15 Qz84f Qz7d2 Qz9f7 Qz1a0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import Qz1e27 Qz1dc0 Qz1dc1 Qz1e5f Qz1e7c Qz1e7b Qz1dac Qz1dab Qz1dc7 Qz186a Qz1e03 Qz85c Qz1e81 Qze0e Qzf20 Qzd6c Qzd6e Qz5d6 Qz5d4 Qz45f Qz26 Qza01 Qz310 Qzd02 Qz9fa Qz1dcb Qz1029 Qz5d5 Qz1e Qze13 Qzd80 Qz819 Qza12 Qzd77.
Import Qz1e82 Qzb Qz1038 Qz9b Qz30f.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Import Qz1e83 Qz190f Qz18bb Qz1ea7 Qz1e8e Qzd7d Qz190a Qz19cd Qz19cf Qz176e Qz1a7b Qz81c Qzd81 Qz3c6.
Lemma initialized_mutation_journal {F}(start en gate u:state 64 F)written p log:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
creation_journal_names u log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(written_storage_key start en gate written M Base Root Prefix W)as(st & key & j & Visit & Path & _ & Initial & _ & Old).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,fixed_journal_global k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ (path_code _ _ (proj1 M) _ _ Visit) Stable Full)). }
destruct journal_globals_fixed as(Journal & Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as <-.
destruct(initialized_tail_journal start st M Base Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
split;[unfold creation_journal_names;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.

Lemma layout_registered_heap {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first(other_segments owns [auth_row written a;auth_row second d])
packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h & aa & dd & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
destruct Scan as(T & h0 & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & ((Packet & _) & _) & IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma extended_query size (owns:word 64->N->Prop) peers key:
owned_query size owns key ->owned_query size(other_segments owns peers)key.
Proof.
intros(Fit & Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b & n & O & Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.

Theorem layout_commit_registration {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate(function_body guestFn_modify_state_commit)u ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
Qz190a.commit_rows u tx fence ->has_word u(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_registration u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(initialized_mutation_journal start en gate u written _ log M Base Root Prefix W At J)as(Names & Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(other_segments owns [auth_row written a;auth_row second d]),key.
split;[exact(layout_registered_heap u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply extended_query;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.




Theorem layout_registered_code_rows {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_code_rows u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(other_segments owns [auth_row written a;auth_row second d]).
split;[exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply Qze0e.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End Qz1eb4.

Module Qz1eb5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.

Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz7a5 Qz7a6 Qz1e2d Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz1e7b Qz1e7a Qz1e8a Qz1e2f Qz1e2e Qz1dad Qzefb Qz377 Qz993 Qz98a Qzaf Qz5d6 Qz5d4 Qz1e79.
Import Qz1e8b Qz1e8f Qz1e8e Qz1eaa Qz1ea7 Qz1ea1 Qz1ca0 Qz1eb2 Qz1deb Qz7f2.
Import Qz1eb3 Qz1e83 Qze93.
Definition lookup_row_inputs {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz1d0.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows(set_locals ls(dec_clock u))written second a d.
Definition query_row_inputs {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows v written second a d).
Import Qz1eb4 Qz190f Qzd6c.
Definition initialized_journal_at {F}(s:state 64 F)(written:word 64):=
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
creation_journal_names s log /\ w2n log+journal_bytes<=w2n written.
Definition mutation_from_journal {F}:mutation_guard F:=fun s written claim=>initialized_journal_at s written ->claim.
Definition physical_writer_inputs {F}:=writer_inputs_with (@mutation_from_journal F) (@lookup_row_inputs F)(@query_row_inputs F).
Local Opaque evaluate arithmetic_reader bodyof guestAst guest_table.
End Qz1eb5.

Module Qz1eb6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz10e2 Qz1038 Qz102a Qz197 Qz2ef Qzd12 Qza1 Qz505 Qz1d0 Qz1dd Qzf Qzd Qz1029 Qz125c Qz1033 Qzd13 Qz1b8 Qz1e2 Qz9a8 Qz143a Qz1e3 Qz1e Qzd5 Qz1a0 Qz8a Qzb0 Qz847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1265 Qz1e7f Qza12 Qz9a7 Qz1dbf Qz30f Qze83 Qzf20 Qzd8d Qz1a0 Qz1700 Qzd81 Qz89e Qzd7b Qz9cd Qz2be Qzf12 Qz96 Qz819 Qzc4 Qz12c Qz1bd Qz2ef Qz848 Qzb Qz9b Qzd7f Qzdfe Qzc45 Qz1901 Qzd77 Qzd7d.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1518 Qz176f Qz1210 Qza01 Qz186a Qz1dab Qzc42 Qzd75 Qz1dac Qz17de Qz1e5d Qz1e83 Qz1e7b Qz1e03.

Import SourceSemantics Parameters.
Import Qz1e84 Qz9af Qz9b0 Qz257 Qz15 Qz1dc7 Qz45f Qz26 Qz85c Qz1dc9 Qza01 Qz84f.

Import Qz1e88 Qz1e89 Qz1e7a Qz125c Qz1e7d Qz1eb5 Qz17aa.

Definition query_reader_inputs {F} root(e:state 64 F)written second:=
(forall g u,In g account_mark_names ->reached root e(bodyof g)u ->query_setter_registration u written second) /\
(forall u hp a d,reached root e getcode u ->heap_ptr_at u hp ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows u written second a d).

Lemma query_local_frame {F}(s:state 64 F)ls written second:
query_setter_registration s written second ->query_setter_registration(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in *.
assert(G0:instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs & tx & msg & fence & first & owns & Tables & Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top & os & fs & ws & P & Al & Cap & _).
apply(reserved_tables_across_older_frame s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.

Theorem reader_inputs_supply_query input ctxt s0 k en gate written second f e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate(bodyof f)e ->account_query f=true ->
query_reader_inputs(bodyof f)e written second ->query_row_inputs(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q (Accounts & Codes);split;[|exact Codes].
assert(C:code e=guest_table)by exact(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)Visit))).
intros v Hit;destruct(query_setter_reader f e v Q C Hit)as(q & u & xs & ls & (At & Here & ->) & [Acct|Code]).
- destruct Acct as(g & Name & Entry);exact(query_local_frame u ls written second (Accounts g u Name Entry)).
- destruct Code as(getter & Enter & Path).
refine(code_query_registration input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order
(reached_trans _ _ _ _ _ _ Visit Enter) Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End Qz1eb6.

Module Qz1eb7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz10e2 Qz1038 Qz102a Qz197 Qz2ef Qzd12 Qza1 Qz505 Qz1d0 Qz1dd Qzf Qzd Qz1029 Qz125c Qz1033 Qzd13 Qz1b8 Qz1e2 Qz9a8 Qz143a Qz1e3 Qz1e Qzd5 Qz1a0 Qz8a Qzb0 Qz847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1265 Qz1e7f Qza12 Qz9a7 Qz1dbf Qz30f Qze83 Qzf20 Qzd8d Qz1a0 Qz1700 Qzd81 Qz89e Qzd7b Qz9cd Qz2be Qzf12 Qz96 Qz819 Qzc4 Qz12c Qz1bd Qz2ef Qz848 Qzb Qz9b Qzd7f Qzdfe Qzc45 Qz1901 Qzd77 Qzd7d.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1518 Qz176f Qz1210 Qza01 Qz186a Qz1dab Qzc42 Qzd75 Qz1dac Qz17de Qz1e5d Qz1e83 Qz1e7b Qz1e03.

Import SourceSemantics Parameters.
Import Qz1e84 Qz9af Qz9b0 Qz257 Qz15 Qz1dc7 Qz45f Qz26 Qz85c Qz1dc9 Qza01 Qz84f.

Import Qz1e88 Qz1e89 Qz1e7a Qz125c Qz1e7d Qz1eb5 Qz17aa.

Import Qz1eb6 Qzefb Qz1eb3 Qz1de7 Qz1de4 Qz1e0a Qz1eb4 Qz1773 Qzd77 Qzd80 Qzd81.
Definition gate_reader_inputs {F}(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->query_reader_inputs after_set_for gate written second.
End Qz1eb7.

Module Qz1eb8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz13b Qz422 Qzd5.
Import Qz1206 Qz1d2 Qz2c0 Qz129 Qz2d9 Qz11 Qz8a.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
has_word s(strlit "out_size")size /\(size=n2w 0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F) ev rec tail:
code s=guest_table ->separated_records ev rec tail ->output_window s rec ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo (size & Size & Window) Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");child_gas_load 128]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Mem:memory st=memory s) by exact(f_equal (@memory 64 F) Same).
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:has_word st(strlit "actual")actual) by(unfold has_word,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size) by(unfold actual;rewrite selected_nat;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;rewrite A in Body;cbn [ValWord word_cmp] in Body.
destruct(decide(actual=n2w 0)) as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & W)].
+ rewrite Z in Bound;change(w2n actual<=0) in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:has_word st(strlit "out_start")off) by(unfold st,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base)) by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=guest_table) by(change(code(state_frame st)=guest_table);rewrite Fr;exact C).
pose proof(sum_of_loads st (gas_load(strlit "ev")24)(Var Local(strlit "out_start")) base off Bs Here) as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(return_copy_preserves_meter st u ev rec tail _ (gas_load(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w (w2n actual) Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End Qz1eb8.

Module Qz1eb9.
Import Qz1c9c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz13b Qz422 Qzd5.
Import Qz1206 Qz11 Qz8a.
Import Qz1eb8 Qz2d9 Qz1c98 Qz1d2 Qz2c0 Qz129 Qza0.
Import Qz102a Qz1038 Qz1c9b Qz1029.
(* finish_child's own copy memcpy([ev+24]+out_start,[ev+144],actual), actual=min(out_size,[child+128]): every memcpy site of
   finish_child lies inside cleanup_copy, and there output_window (out_size=0, or [ev+24]+out_start+out_size<=rec) bounds it. *)
Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")
[Op asm.Add[gas_load(strlit "ev")24;Var Local(strlit "out_start")];gas_load(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:cleanup_copy=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");child_gas_load 128]
(If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.

Lemma cleanup_memcpy_operands {F}(s u:state 64 F) q args size:
code s=guest_table ->has_word s(strlit "out_size")size ->
lreach cleanup_copy s q u ->calls_here q(strlit "memcpy")args ->
forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->
exists len,eval s(child_gas_load 128)=Some(ValWord len) /\
w2n n=N.min(w2n size)(w2n len) /\0<w2n n /\
forall base off,eval s(gas_load(strlit "ev")24)=Some(ValWord base) ->
has_word s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & val & z & En & Call & Sh & R1)];[notsite Here|].
pose proof En as(vs & Args & Look & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(setv_here _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite selected_nat;reflexivity).
destruct(lreach_if _ _ _ _ _ _ R1)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply lreach_plain2 in Rb;destruct Rb as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ <-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as <-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite <-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:has_word st(strlit "out_start")off)by(unfold st,has_word;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base))by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(sum_of_loads st(gas_load(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.

Theorem cleanup_bulk {F}(s u:state 64 F) q f args rec:code s=guest_table ->output_window s rec ->
lreach cleanup_copy s q u ->calls_here q f args ->bulk_f f=true ->bulk_below u f args rec.
Proof.
intros C(size & Size & Window) R Here Bf.
destruct(bulk_cases f Bf)as[->| ->];[exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(cleanup_memcpy_operands s u q args size C Size R Here d src n Av)as(len & _ & Min & Pos & Dst).
destruct Window as[->|(base & off & Base & Off & Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & ?Ew & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Import Qz49c Qz4a4 Qz2d7.
Local Opaque evaluate guest_table guestAst.
Lemma cleanup_message_arm {F} (ds s:state 64 F):
evaluate(If(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0))) failed_message_arm returned_message_arm,ds)=(None,s) ->
exists arm,(arm=failed_message_arm \/ arm=returned_message_arm) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.

Lemma global_assign_view {F} key e(s t:state 64 F):
evaluate(Assign Global key e,s)=(None,t) -> memory t=memory s /\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;split;reflexivity|discriminate].
Qed.
Lemma skipped_creation_identity {F} (s mid:state 64 F) w:
eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=false ->evaluate(creation_finish_prefix,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match creation_finish_prefix with If _ a _=>a|_=>panLang.Skip end).
pose proof(if_zero_enter _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as <-;reflexivity.
Qed.
Lemma switched_parent_binding {F}(en:state 64 F) actual ch value rec parent:
eval en(Var Global(strlit "cur_cont"))=Some actual ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell en rec 0=panSem.Word parent ->
eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(read_record 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as <-.
lazymatch type of Read with eval ?st _ = _ => apply(record_value st rec 0 parent value);[|exact Cell|exact Read] end.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma switch_sets_parent {F}(sn mid ds:state 64 F) e parent:
has_word sn(strlit "parent")parent ->
evaluate(Assign Global(strlit "ev")(Var Local(strlit "parent")),sn)=(None,mid) ->
evaluate(Assign Global(strlit "cur_cont")e,mid)=(None,ds) ->
FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent).
Proof.
intros Par A B;rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;rewrite Par in A.
destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval _ e)as[v|]in B;[|discriminate].
destruct(is_valid_value _ _ _ _)in B;[injection B as <-|discriminate].
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Ltac keepseq P R Here E:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & E & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Lemma finish_copy_arm_parent {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros R Here.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_ =>
destruct(cleanup_message_arm ds w3z Arm)as(arm & Which & Run);
exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]] end.
all:destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
all:destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).

all:pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

Lemma finish_copy_arm_memory {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\ (arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_parent e u q args Site Here)
as(ds & arm & s & D & Mem & _ & Which & Run & Scope & Copy);exists ds,arm,s;auto 8.
Qed.

Lemma finish_to_cleanup {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists s,lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_memory e u q args Site Here)
as(ds & arm & s & _ & _ & _ & _ & Scope & Copy);now exists s.
Qed.
(* finish_child's memcpy sites from the entry e, given lead's output_windows at the entry (every reached cleanup_copy
   state has the output window against rec). *)



Import Parameters.
Import Qz1207 Qz1973.
End Qz1eb9.

Module Qz1eba.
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
Import Qz1eb9 Qz1c6b Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12c Qz12a Qz136 Qzd9f Qz30f Qzef0 Qzeec Qz1e Qzf0e Qz2d0 Qz1a0 Qzf Qzd Qz1d0 Qz314 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* L1 lexical transport: every stack_push site of finish_child in the message branch is the push of one of the two
   message arms, reached from the dispatch state after the arm's prefix callees. *)
Lemma call_leaf {F} o f xs(s u:state 64 F) q:lreach(panLang.Call o f xs)s q u ->
match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs /\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma global_assign_keys {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) ->
(exists v,eval s ex=Some v /\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.

Definition message_push_prefix {F}(ds u:state 64 F):=
(exists a b c,evaluate(rollback_child_call,ds)=(None,a) /\evaluate(child_merge_call,a)=(None,b) /\
evaluate(refund_if_charged,b)=(None,c) /\evaluate(message_set_retdata,c)=(None,u)) \/
(exists a,evaluate(incorporate_success_call,ds)=(None,a) /\evaluate(message_set_retdata,a)=(None,u)).

Lemma finish_push_message {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
message_push_prefix ds u.
Proof.
intros R Here.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold message_push_prefix.
+ left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_ & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+ right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(x & Ex & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_ & ->).
exists a;split;[exact Ea|exact Ex].
Qed.

Import Qz2ef Qz1e3.
Lemma placed_stack_frame {F}(s t:state 64 F) ev:memory t=memory s ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->placed_stack s ev ->placed_stack t ev.
Proof.
intros Mem Fp Sp(base & sp & cap & fp & top & C8 & C16 & C232 & Rest).
exists base,sp,cap,fp,top;unfold gas_cell in *;rewrite Mem,Fp,Sp;auto.
Qed.

(* L1 at the message-arm push sites: the active frame is the parent and its stack is writable.  Entry facts at the
   finish_child entry e; the rollback frame and the success frame (with the heap bound after it) stay explicit. *)





Theorem message_push_writable_room {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.

Theorem message_push_writable_keys {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.
End Qz1eba.

Module Qz1ebb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz174a Qz17ce Qz17d1 Qz17d2 Qz17d0 Qz1972 Qz1970 Qz1936 Qz489 Qz487 Qz483 Qzd9f Qz2d0 Qzb Qzf Qzd Qz1d0 Qz1dd Qz2ef Qz1e Qz13fd Qze74 Qz257 Qzd6c Qz281 Qz12c Qz200 ProtectedGlobal Qz196f Qz196e Qz12dc Qz30f Qzd80 Qzd77 Qz2da Qzee9 Qzef6 Qz1252 Qz377 Qz505 Qz1a0 Qz9b Qz1bd Qza0 Qz136.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1973 Qz1983 Qz1982 Qz1793 Qz3c6 Qz191 Qzd93 Qzdd1 Qz769 Qz1976 Qz1984 Qz1985 Qz1720 Qz197b Qzc4.
Import Qz2c0 Qz1d1 Qza1 Qz1c41 Qz959 Qz248 Qz257 Qz957 Qz125c Qz47c Qz12dc Qz1972 Qz1d0.
(* P5 child catch: finish_child raises EvmErr only after it switched to the parent frame, so the catch sees the parent layout. *)
Import Qz1029 Qz1c44 Qz1e3 Qz1c42 Qz18f Qz477 Qz8e Qz1c43 Qz16f3.
Import lemmas.
(* P5 child catch: switch_geometry from the finish_child entry facts. *)
Import Qz1c45 Qz30f.
(* P5 child sites: lexical reach stays among the lexical subterms; finish_child never calls frame_exception lexically. *)
Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b
| Seq a b|If _ a b=>lsub a++lsub b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h
| _=>[] end.
Lemma lsub_closed:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
Proof.
fix IH 1;intros root p I r J.
destruct root as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I|-*;destruct I as[<-|I];try exact J;right;try contradiction.
- exact(IH b p I r J).
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- exact(IH b p I r J).
- destruct o as[[d[[t[k h]]|]]|];try contradiction;exact(IH h p I r J).
- exact(IH b p I r J).
Qed.
Lemma head_in p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F) q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;
first[exact(head_in _)|apply in_or_app;left;exact(head_in _)|apply in_or_app;right;exact(head_in _)
|destruct(negb _);apply in_or_app;[left|right];exact(head_in _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F) q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(lsub_closed root p IH q(lchild_sub p s q u L)).
Qed.
Definition calls_exception(p:prog 64):bool:=match p with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(calls_exception p))(lsub(function_body guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_exception_unreached {F}(fin u:state 64 F) q args:
lreach(function_body guestFn_finish_child)fin q u ->calls_here q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[calls_here]in H;try contradiction;destruct H as[-> _];cbn[calls_exception]in All;
rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End Qz1ebb.

Module Qz1ebc.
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
Import Qz1eb9 Qz1c6b Qz1eba Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12c Qz12a Qz136 Qzd9f Qz30f Qzef0 Qzeec Qz1e Qzf0e Qz2d0 Qz1a0 Qzf Qzd Qz1d0 Qz314 Qzb Qz2ef Qz1e3 Qz2c0 Qz769 Qz11ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The lexical dispatch state of finish_child is unique, and when cleanup_copy is reached it is the message-branch
   dispatch.  This turns the Keep premise of saved_finish_copy_above / initialized_finish_copy into frame facts at the
   one actual dispatch state. *)
Fixpoint psize(p:prog 64):N:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b
| Seq a b|If _ a b=>1+psize a+psize b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h
| _=>1 end.
Lemma lsub_size:forall p r,List.In r(lsub p) ->psize r<=psize p.
Proof.
fix IH 1;intros p r I.
destruct p as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I;destruct I as[<-|I];try lia;try contradiction.
- pose proof(IH b r I);cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
- destruct o as[[d[[t[k h]]|]]|];try contradiction;pose proof(IH h r I);cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
Qed.
Lemma no_reach {F} X(s u:state 64 F) q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(lsub_size X q(lreach_sub X s u q R));lia. Qed.
Ltac szdiff E:=apply(f_equal psize)in E;vm_compute in E;discriminate E.
Ltac dstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let v:=fresh "v" in let v':=fresh "v" in
let E:=fresh "E" in let E':=fresh "E" in let Hv:=fresh "Hv" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R1)as[(E & _)|(v & E & P1 & Ra)];[exfalso;szdiff E|];
destruct(tdecl _ _ _ _ _ _ _ _ _ P R2)as[(E' & _)|(v' & E' & _ & Rb)];[exfalso;szdiff E'|];
rewrite E in E';injection E' as Hv;subst v';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Ltac sstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let w:=fresh "w" in let w':=fresh "w" in
let E:=fresh "E" in let E':=fresh "E" in let Rl:=fresh "Rl" in let Hw:=fresh "Hw" in
destruct(tseq _ _ _ _ _ _ _ P R1)as[(E & _)|[Rl|(w & E & P1 & Ra)]];
[exfalso;szdiff E|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' & _)|[Rl|(w' & E' & _ & Rb)]];
[exfalso;szdiff E'|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.

Theorem dispatch_unique {F}(e d1 d2:state 64 F):
lreach(function_body guestFn_finish_child)e finish_dispatch d1 ->lreach(function_body guestFn_finish_child)e finish_dispatch d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.

(* Reaching cleanup_copy passes through a message-branch dispatch state: entry memory, ev = parent, the other globals
   of the entry, and a word in cur_cont. *)
Lemma finish_min_message {F}(e s:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q s ->calls_here q(strlit "min")args ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof.
intros R Here.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as((cv & Cv & Cc) & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(scalar_load_word _ _ _ Cv)as(cw & ->);exists cw;exact Cc.
Qed.
Corollary finish_cleanup_message {F}(e s:state 64 F):
lreach(function_body guestFn_finish_child)e cleanup_copy s ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(finish_min_message e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.

(* The Keep premise of saved_finish_copy_above / initialized_finish_copy, from entry facts at fin plus the two
   explicit callee frames at the actual dispatch (rollback rows; incorporate_on_success with its heap bound). *)





Theorem saved_keep_room {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.

Theorem saved_keep_keys {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.
End Qz1ebc.

Module Qz1ebd.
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
Import Qz1eb9 Qz1c6b Qz1eba Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12c Qz12a Qz136 Qzd9f Qz30f Qzef0 Qzeec Qz1e Qzf0e Qz2d0 Qz1a0 Qzf Qzd Qz1d0 Qz314 Qzb Qz2ef Qz1e3 Qz2c0 Qz769 Qz11ad.
Open Scope N_scope.
Import Qz1ebc Qzf11 Qz1720 Qz197a Qzf60 Qz1ae1 Qz496 Qzc7 Qz6f Qzeb Qze32 Qza12 Qze00.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The child local at the lexical dispatch state is the entry's ev. *)
Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0 & _)|(v & E & P1 & R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(E0 & _)|[Rl|(w & E & P1 & R1)]];
[exfalso;szdiff E0|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma dispatch_child {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(_ & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(_ & Lev).
rewrite Lrec,Lev,(frame_slot_sound(strlit "child") creation_finish_prefix eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.

(* Rollback frame: an unchanged rollback (both snapshots cover) keeps all memory; a changed one needs bounded rows. *)
Definition rollback_ready {F}(s:state 64 F)(child:word 64):=
(snapshot_covers(memory s)child 168 264 /\snapshot_covers(memory s)child 176 272) \/
exists hp a b,child_access_rows s hp child a b /\w2n hp<=w2n child.
Lemma rollback_ready_fields {F}(s t:state 64 F)(child parent:word 64):
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record parent ->w2n child<=w2n parent ->
rollback_ready s child ->evaluate(rollback_child_call,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A & B)|(hp & a & b & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)] E.
- destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch A B E W)as(_ & Mem & _).
intros i _;unfold gas_cell;apply Mem.
- exact(rollback_parent_fields s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma rollback_ready_frame {F}(s t:state 64 F) child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
rollback_ready s child ->rollback_ready t child.
Proof.
intros Mem Dom Byte[(A & B)|(hp & a & b & R & Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(rollback_rows_same_heap s t hp child a b Mem Dom Byte R) Floor).
Qed.

(* An empty-collection incorporate_child_on_success keeps all globals as well as the parent fields. *)



Import SourceSemantics.
Import Qz143a Qza0 Qzf46.
(* The two message-dispatch callee frames, in the premise form of the _keys theorems. *)
Lemma dispatch_roll_frame {F}(fin:state 64 F)(ev parent:word 64):
mapped fin ->active_child fin ev ->frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->rollback_ready fin ev ->
forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Ch:has_word ds(strlit "child")ev)by(unfold has_word;rewrite(dispatch_child fin ds D);exact Ev).
assert(Rd:rollback_ready ds ev).
{ apply(rollback_ready_frame fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D))|exact Ready]. }
exact(rollback_ready_fields ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.



(* The state after the creation run is the entry of the rest of finish_child. *)
Definition creation_rest:=match drop_declarations 11(function_body guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma no_reach_sz {F} X(s u:state 64 F) q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma lchild_size {F} p(s:state 64 F) r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma lreach_self {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_ & ->)|(r & w & L & R')];[reflexivity|exfalso].
destruct(lchild_size _ _ _ _ L)as[(g & b & E)|Lt];[exact(NW g b E)|].
pose proof(lsub_size r p(lreach_sub r w u p R'));lia.
Qed.
Lemma creation_rest_reach {F}(e sn mid:state 64 F):
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
lreach(function_body guestFn_finish_child)e creation_rest mid.
Proof.
intros R Run.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

(* Every lexical dispatch state comes from the actual creation_finish_prefix run (skipped or not). *)
Lemma dispatch_run {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
exists sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
memory ds=memory mid /\locals ds=locals mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

(* The creation-arm callee frames at x=set_var empty v ds: the rollback from rollback_ready after the actual creation
   run, the success from empty collections at x; populated collections stay explicit. *)
Lemma creation_roll_frame {F}(fin:state 64 F)(rec ev parent:word 64):
mapped fin ->active_child fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell fin rec 0=panSem.Word parent ->
frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid ev) ->
forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(dispatch_run fin ds D)as(sn & mid & Lsn & Frame & Ch & Cr & Mem & Loc & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:has_word(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds D);exact Ev. }
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Frame;exact(proj1 M)).
assert(Rx:rollback_ready(set_var(strlit "empty")v ds)ev).
{ apply(rollback_ready_frame mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(state_frame sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(mapped_preserved _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(state_frame sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(rollback_ready_fields _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End Qz1ebd.

Module Qz1ebe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz1dc9 Qz844 Qz1ebd Qz12c Qz96 Qza0 Qz1192 Qz309 Qz1ee Qz463 Qz462.
Definition authorization_recipient_seed {F}(en:state 64 F):=exists msg key hp,
eval en authorization_msg=Some(ValWord msg) /\heap_ptr_at en hp /\w2n msg+176<=w2n hp /\
sourceBase<=w2n key /\w2n key+27<=w2n hp /\gas_cell en msg 32=Word key.

Lemma recipient_value_at {F}(s:state 64 F)msg key value:
has_word s(strlit "msg")msg ->gas_cell s msg 32=Word key ->eval s recipient_read=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem initialized_recipient_key input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->authorization_recipient_seed en ->recipient_key_below en.
Proof.
intros D start Root(msg & key & hp & Read & Hp & Room & Low & High & Slot) u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in R.
change(lreach deleg_body en (Dec (strlit "msg") One authorization_msg
(Dec(strlit "te")One(authorization_read 8)(Dec(strlit "benv")One(authorization_read 0)
(DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)))) en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad & _)|(v & V & P1 & R1)];[discriminate Bad|rewrite Read in V;injection V as <-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad & _)|(te & T & P2 & R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad & _)|(ben & Bn & P3 & R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in *.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad & _)|(body & ls & rt & rv & fin & Enter & Run & _ & P4 & R4)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W & I & F).
destruct(source_heap_region start caller constructor_binding (DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)
M(declaration_base _ _ _ D) W I eq_refl eq_refl F eq_refl At)as(h & Ptr & Base & Limit & Align).
change(heap_ptr_at en h)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(authorization_table_entry caller body ls rt (proj1 Me)Enter)as(-> & KL & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align
ltac:(vm_compute;reflexivity) KL Cap Run)as(-> & stop & New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in *.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
pose proof(constructor_heap_prefix (set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:has_word gate(strlit "written")hp)by apply cont_here.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad & _)|[Inside|(z & Insert & P5 & R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad & _)|(? & ? & L & _)];[discriminate Bad|inversion L].
- destruct(first_written_effect _ _ _ _ _ (path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P4)) Written New Insert)
as(_ & Loc & _ & _ & Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad & _)|(rd & rl & rr & val & mid & Call & Zero & _ & P6 & R6)];[discriminate Bad|].
pose proof(lreach_self (Seq optional_recipient before_set_for) _ _ ltac:(intros;discriminate) R6)as ->.
destruct Call as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ (proj1 Me)P5)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (lreach_code _ _ _ _ (proj1 Me)P5) Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in *.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold has_word in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as <-.
assert(Msg:has_word cond(strlit "msg")msg).
{ unfold has_word;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:gas_cell cond msg 32=gas_cell z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:gas_cell gate msg 32=gas_cell en msg 32)by exact Kept.
assert(Final:gas_cell cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans (Old _ (or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(recipient_value_at cond msg key value Msg Final Actual)(conj Low High)).
Qed.

Import Qz18dd Qzf20.
End Qz1ebe.

Module Qz1ebf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd8 Qz1dd7 Qz1dcd Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz12dc Qzfe8 SiteEm Qz1029 Qz125c Qz1d0 Qz30f Qz1dd Qz15 Qz1e Qzd Qzf Qz2ef Qz1700 Qz1038.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dd9 Qz1ddc Qz163f Qz1640 Qz310 Qz248 Qz1e2 Qz10bb Qz1e3.
Definition delete_call (p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel")
|_=>false end.
Example delegated_destroy_check:
forallb(fun p=>negb(delete_call p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(delete_call p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_destroy_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "destroy_storage") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.

Theorem delegated_destroy_caller {F}(en s:state 64 F) site:
code en=guest_table ->reached deleg_body en site s ->delete_call site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof. exact(delegated_destroy_site delete_call en s site (proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.

Theorem delegated_destroy_origin {F}(en z:state 64 F):
code en=guest_table ->reached deleg_body en(journal_root true)z ->
exists writer,reached deleg_body en(function_body guestFn_destroy_storage)writer /\
reached(function_body guestFn_destroy_storage)writer(journal_root true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names & Parents & _).
destruct(reached_incoming journal_function_start(fun _=>false)Qz163f.journal_name Names Parents
deleg_body en z (journal_root true) C eq_refl eq_refl At eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold Qz163f.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(delegated_destroy_caller en s p C Prior D)as(w & W & L).
exists w;split;[exact W|exact(enter_observed_call _ w p s _ xs _ ls rt(lreach_reached _ _ _ _ L)Here Enter)].
Qed.
End Qz1ebf.

Module Qz1ec0.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd Qze66 Qzb Qz3c6 Qz1e Qzb0 Qz2ef Qz1d0 Qze00 Qzdff Qzd81 Qzf Qza12 Qz15 Qz1a0 Qza0c Qz9b.

Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_delete_cell_above_heap {F}(s t:state 64 F)hp row ret a:
reusable_instance_ready s hp row ->w2n hp<=w2n heap_limit ->code s=guest_table ->
has_word s(strlit "t")(table_address row) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(runtime_delete_writes s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base & Width & Stride & Arrays).
intros(b & n & Segment & Cell & CellEnd).
destruct(reusable_table_contents_segments s hp _ _ _ _ Arrays Base Stride b n Segment)
as(_ & _ & End).
change scratchStart with (w2n heap_limit) in Above;lia.
Qed.
End Qz1ec0.

Module Qz1ec1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12c Qzd Qz17be Qz17c4 Qzb Qzd6c Qz1e Qz2ef Qza0 Qz1d0 Qze66 Qz17ba Qzd81 Qz1ec0 Qz1188 Qzf Qza12 Qz848 Qz89e Qz9b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation table_del := (function_body guestFn_htab_del).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem returning_clear_storage_mark_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exact(reusable_set_high s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.

Theorem returning_clear_storage_delete_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(returning_delete_cell_above_heap inside last hp row v a Ready Hi
(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End Qz1ec1.

Module Qz1ec2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd80 Qz12c Qzd Qz17be Qz17c4 Qzb Qzd6c Qz1e Qz2ef Qza0 Qz1d0 Qze00 Qzf12 Qz17ba Qzd81 Qze01 Qz1188 Qz819 Qza12 Qz848 Qz1a0 Qz89e.

Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma message_word_in_interval(msg fence first a:word 64):
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
contained_word msg 176 a ->contained_word fence (w2n first-w2n fence)a.
Proof. unfold contained_word;lia. Qed.

Theorem returning_clear_storage_mark_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Low:88<=w2n fence)
by(exact(proj1(Bounds _ _ Own))).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a
Low ltac:(lia)ltac:(lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
(message_word_in_interval msg fence first a Fence Msg Cell)).
Qed.

Theorem returning_clear_storage_delete_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Disjoint:apart_from(fun b len=>b=fence /\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row fence (w2n first-w2n fence)a Disjoint(message_word_in_interval msg fence first a Fence Msg Cell))).
unfold contained_word in Cell;apply Writes;[left;lia|lia].
Qed.
End Qz1ec2.

Module Qz1ec3.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qz96 Qz1bd Qz1e Qze02 Qz1170 Qza0 Qzf12 Qzdff Qzd81 Qz171c Qz819 Qza12 Qz848 Qzf95 Qz1a0 Qza0c Qze32 Qz9b.

Open Scope N_scope.

Theorem runtime_key_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp selected key ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop & target & Next & Span & Addr & Width & Done & Tables & Keep).
split;[exact Tables|].
pose proof R as(h & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next (proj1 Span) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(Low & Len & Top).
exact(reusable_set_segment s t hp selected key value ret (proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(apart_as_segments _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem runtime_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address selected)(array_order(table_arrays_at selected))
(array_capacity(table_arrays_at selected))key hp(table_bytes selected) ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(runtime_key_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit (or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End Qz1ec3.

Module Qz1ec4.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import Qzd80 Qz84d Qz12c Qz1bd Qzc45 Qzf0f Qzd81 Qza12 Qz848 Qz1a0 Qz89e Qze32.

Open Scope N_scope.

Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:
List.Forall2 P xs ys ->List.In x xs ->
exists i y,List.nth_error xs i=Some x /\List.nth_error ys i=Some y /\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros [<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i & y & Left & Right & Good);exists(S i),y;auto.
Qed.

Theorem runtime_transaction_read_apart {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec changed:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address changed) ->reusable_instance_ready s hp changed ->
forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from(instance_segments row)changed.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Heap Member Different Field Ready base off row Read Slot Live.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
set(members:=(old++fresh)++warm)in *.
assert(Chosen:forall base spec row,represents_block_row s base spec row ->List.In row members ->
forall expected,reusable_instance_ready s hp expected ->
gas_cell s base(record_offset spec)=Word(table_address expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_ & Value) & _ & _).
apply(reusable_address_unique s hp hp item Expected (proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i & selected & AtSpec & AtSel & Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(table_address changed)(map table_address fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map table_address fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj (map table_address old) (map table_address fresh) Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In account_index_table (block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ account_index_table Block MemberBlock)
as(j & peer & _ & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs account_index_table peer Bind InPeer row (proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between (table_address row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite <-Eq].
- destruct(row_at_index _ _ _ (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))
as(j & peer & AtRead & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx (Build_record_table 8 20 24 32) peer Bind InPeer row
(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map table_address fresh)i=Some(table_address changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map table_address fresh)j=Some(table_address row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map table_address fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End Qz1ec4.

Module Qz1ec5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qze0e Qz12c Qzd Qz17c4 Qzb Qz1b8 Qz96 Qz1bd Qz1e Qze13 Qze02 Qz2ef Qz1170 Qz1d0 Qzd81 Qz1ec3 Qz116a Qz1188 Qz1ec4 Qzf Qz819 Qza12 Qza01 Qz84f Qz848 Qzf95 Qz1a0 Qza0c Qz89e Qze32 Qz9b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_indexed_clear_storage_mark {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->reached clear_storage en table_set s ->
(forall hp row key,heap_ptr_at s hp ->gas_cell s tx 24=Word(table_address row) ->
reusable_instance_ready s hp row ->has_word s(strlit "key")key ->truncate_row s hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)) ->
evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables Member Field)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row & Query).
refine(runtime_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _
(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row
Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.

Theorem returning_indexed_storage_key {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
code s=guest_table ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->R s ->read_indexes s bs tx ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Code Key (Before & After) Tables Reads Run.
set(buf:=block_key_address bs)in *.
destruct(storage_key_range s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split.
- exact(runtime_storage_key_frame s t bs pl rows n bo arr tx log builder msg fence first
Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr Stop (N.le_refl _) Domain Byte _ _ _).
+ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Words;left;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64)
by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold segment_apart in Away;unfold contained_word in Cell.
apply Words;lia.
Qed.
End Qz1ec5.

Module Qz1ec6.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzb Qz248 Qz310 Qz957 Qz1dd Qz30f Qz1d0 Qz33f Qzf Qz1726 Qz1e2 Qz190b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Local Definition storage_mark(p:prog 64):bool:=
match p with Call(Some(None,None))f
[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&
bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
| _=>false end.

Local Definition mark_parent(p:prog 64):bool:=
match p with
| Seq a b=>storage_mark a &&negb(storage_mark b)
| DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make")
| _=>false end.

Local Definition out_of_scope_parent(p:prog 64):bool:=
match p with Seq a _=>storage_mark a|_=>false end.
Local Definition nested_callees:=Eval vm_compute in call_closure 5000 [](Qz957.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))nested_callees.
Local Definition unexpected_set(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p)
| _=>false end.

Local Example storage_mark_checked:
origins_checked storage_mark mark_parent no_origin /\
excludes_site(disallowed_parent storage_mark mark_parent)(fun _=>true)clear_storage=true /\
forallb(excluded_entry unexpected_set in_clear)(functions guestAst)=true /\
excludes_site unexpected_set in_clear clear_storage=true /\
forallb(excluded_entry out_of_scope_parent in_clear)(functions guestAst)=true /\
excludes_site out_of_scope_parent in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example storage_key_decl:
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [in_clear].

Local Lemma reached_storage_mark {F}(en caller:state 64 F)site args:
code en=guest_table ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_ & _ & Sites & Safe & _).
pose proof(excluded_reach _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
cbn[unexpected_set]in Good;apply Bool.negb_false_iff;exact Good.
Qed.

Theorem clear_storage_mark_uses_key_buffer {F}(en caller:state 64 F)site args buf:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->has_word caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl & Parents) & Root & _ & _ & Local & Scope).
pose proof(reached_storage_mark en caller site args Code At Call)as Mark.
destruct(reached_incoming storage_mark mark_parent no_origin Decl Parents clear_storage en caller site
Code Root eq_refl At Mark)as(p & s & Visit & Edge & [Parent|(f & xs & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(excluded_reach _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(path_code _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1 &&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[mark_parent]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+ match goal with Entry:Qz1d0.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
discriminate Mark.
+ match goal with Entry:Qz1d0.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
assert(ReachedKey:reached clear_storage en storage_key(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(transfer_table_bindings_at_reached en _ _ _ (or_intror(or_introl eq_refl))Code ReachedKey);
[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(storage_key,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_ =>
pose proof(returning_storage_key_is_buffer (set_locals ls(dec_clock s)) _ buf ret Cs Global Fit KeyRun)as ->
end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Lemma storage_mark_key_operand p args:
storage_mark p=true ->calls_here p(strlit "htab_set")args ->
exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.

Local Example storage_mark_decl:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem clear_storage_mark_entry_key {F}(en caller:state 64 F)site args buf ls rt:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->
Qz1d0.entry_call caller(strlit "htab_set")args(function_body guestFn_htab_set)ls rt ->
has_word (set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(clear_storage_mark_uses_key_buffer en caller site args buf Code Buf Fit At Call)as Key.
destruct(storage_mark_key_operand site args (reached_storage_mark en caller site args Code At Call)Call)
as(field & value & ->).
destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz1ec6.

Module Qz1ec7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qze6d Qzd Qzb Qz96 Qz1bd Qz1e Qze02 Qzf12 Qzdff Qzd81 Qz171c Qz18c2 Qzf Qz819 Qza12 Qz848 Qzf95 Qz1a0 Qza0c Qz1189 Qz89e Qze6a Qze32 Qz9b.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_key_set_keeps_fields_and_regions {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer) /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop & target & Stop & Span & Address & Size & New & Tables & Keep).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(widen_truncate_row t hp stop other (proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment s t hp r key value ret (proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell).
Qed.

Theorem returning_transaction_key_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(returning_transaction_key_set_keeps_fields_and_regions s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(Tables & Cells & Links & Regions).
exact(conj Tables(conj Cells Links)).
Qed.

Theorem returning_transaction_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(returning_transaction_key_set_keeps_linked_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit (or_introl Key)Map T K V Run).
Qed.
End Qz1ec7.

Module Qz1ec8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz505 Qz12c Qzd Qzd80 Qze0e Qz1ec1 Qz1ec2 Qz1ec5 Qz17c4 Qzb Qz248 Qz1b8 Qz96 Qz1190 Qz1e Qze13 Qze02 Qz957 Qz959 Qzc45 Qz118a Qz2ef Qz95a Qz118f Qz1170 Qza1 Qzf0f Qz1dd Qz30f Qzec4 Qz1d0 Qz489 Qz1ec6 Qzd81 Qz1188 Qz1ec7 Qzf Qz819 Qza12 Qza01 Qz84f Qz848 Qzf95 Qz1a0 Qza0c Qz118b Qz1e2 Qz1189 Qz89e Qz190b Qze32 Qz9b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz957.callees clear_storage).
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

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_storage_clear_reached_call_with_message {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,contained_word msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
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
clear_storage en site caller _ _ Closed Prefix (reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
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
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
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
destruct(returning_indexed_clear_storage_mark en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next & ReadNext).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & RecordCell & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
* split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(returning_clear_storage_mark_keeps_high_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(returning_clear_storage_mark_keeps_message_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(Message a Cell).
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
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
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
destruct(old_owned_region_keeps_transaction_fields z t bs pl rows n bo arr tx log builder msg fence first
hp hp (block_key_address bs)64 Tables Ptr Stop (N.le_refl _)Buffer (proj2 Order)Domain Byte Writes)as(Keep & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
* split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold contained_word in Cell;pose proof(proj2 Order);lia.
Qed.

Theorem indexed_storage_clear_reached_call {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(indexed_storage_clear_reached_call_with_message en caller site f args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)
as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End Qz1ec8.

Module Qz1ec9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd80 Qzd77 Qz12c Qz96 Qzd6c Qzdee Qzd78 Qz1170 Qz1707 Qzdff Qzd81 Qz819 Qza12 Qz1a0 Qz9b.

Open Scope N_scope.

Theorem runtime_journal_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(runtime_tables_across_journal s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Read Ptr Stop (proj1 Span) Domain Byte _ _ _).
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(_ & _ & Top).
specialize(Away log journal_bytes b len J Seg).
unfold contained_word in Cell;unfold segment_apart in Away;apply Write;lia.
Qed.
End Qz1ec9.

Module Qz1eca.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd80 Qz12c Qzd Qz1908 Qzb Qz96 Qzd6c Qzdee Qz1bd Qz1e Qze02 Qz118a Qz2ef Qzd78 Qz1170 Qzf2c Qza0 Qza1 Qzf0f Qz1d0 Qzdf4 Qz1ec9 Qzd81 Qz1ec3 Qz171c Qz1188 Qz1ec4 Qz1ec7 Qza12 Qz848 Qzf95 Qz1a0 Qza0c Qz118b Qz1189 Qz89e Qze32 Qz9b.

Import Qz819.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_commit_jset_keeps_fields_and_message {F}(en s t:state 64 F)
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
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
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
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot z base off(table_address q) ->truncate_row z stop q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(runtime_key_set_keeps_read_indexes z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_key_set_keeps_fields_and_regions z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(runtime_msg_state_frame last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(read_indexes_state_frame last t bs tx End ReadsLast)|split;[|split]].
- apply(transaction_field_floor_frame s t tx Floor);intros spec MemberSpec.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell s tx(record_offset spec)).
rewrite End;change(gas_cell last tx(record_offset spec)=gas_cell s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(linked_transaction_field_data last t tx spec(f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:contained_word fence(w2n first-w2n fence)a)by(unfold contained_word in *;lia).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold contained_word in Cell;apply Write;[left;lia|lia].
Qed.
End Qz1eca.

Module Qz1ecb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qz96 Qz3c6 Qze2a Qz1e Qze02 Qzc45 Qz1170 Qzf0f Qze00 Qza0f Qze03 Qzd81 Qz1ec4 Qz819 Qza12 Qz848 Qz1a0 Qza0c Qz89e Qze32.

Open Scope N_scope.

Theorem runtime_transaction_delete_keeps_reads {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
R s ->read_indexes s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address selected) ->truncate_row s hp selected ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address selected) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=selected)
by(apply(reusable_address_unique s hp hp row selected Ready (proj1 Row));congruence).
subst row;exact(proj1(linked_member_delete s t hp selected ret (proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first transaction_fields
spec (table_address selected)ret Tables Member Field Map Tab Run Contents)as(TablesT & Keep & High).
split;[exact TablesT|].
pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(PtrT:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr PtrT (N.le_refl _) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec selected Tables Ptr Member Different Field (proj1 Row)base off q Which Slot Live)as ApartRows.
apply(runtime_delete_writes s t selected hp ret (proj1 Row)Code Tab Run).
intros(addr & size & Target & CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qz1ecb.

Module Qz1ecc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qz96 Qz1bd Qze2a Qz1e Qze02 Qzc45 Qzf0f Qza0f Qze00 Qze03 Qzd81 Qz18c2 Qzf Qz819 Qza12 Qz848 Qz1a0 Qz1189 Qz89e Qze6a Qze32 Qz9b.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_delete_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(linked_member_delete s t hp r ret (proj1 Linked)(proj2 Linked)Code T Run)as(Deleted & Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=r)by(apply(reusable_address_unique s hp hp row r Ready (proj1 Linked));congruence).
now subst row. }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(table_address r)ret Layout Member Slot Map T Run Contents)as(Tables & Keep & High).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell;apply(runtime_delete_writes s t r hp ret (proj1 Linked)Code T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qz1ecc.

Module Qz1ecd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qz17be Qzb Qzd6c Qzdee Qz1e Qz118a Qz2ef Qzd78 Qz118f Qz1170 Qza0 Qza1 Qzf0f Qz1d0 Qz1ecb Qz17ba Qz1ec9 Qzd81 Qz1ecc Qz1188 Qza12 Qz848 Qz1a0 Qz118b Qz1189 Qz89e Qze32 Qz9b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_storage_delete_keeps_fields {F}(en s t:state 64 F)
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
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Reads & Ordered & Link);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Link spec Member)). }
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_ & ReadsZ).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Ordered:transaction_fields_after_record z tx).
{ apply(transaction_field_floor_frame s z tx Floor);intros spec Member;exact(Old _ (transaction_field_fits spec Member)). }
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
destruct(runtime_transaction_delete_keeps_reads z last bs pl rows n bo arr tx log builder msg fence first
storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot
Selected Stop M T Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_delete_keeps_linked_fields z last bs pl rows n bo arr tx log builder msg fence first
stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_ & CellsLast & LinkedLast).
apply(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+ apply(transaction_field_floor_frame z last tx Ordered);intros spec MemberSpec;exact(CellsLast _ (transaction_field_fits spec MemberSpec)).
+ intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End Qz1ecd.

Module Qz1ece.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz505 Qz2c1 Qz2e3 Qzdaa Qzd Qz24e Qz1d1 Qza0 Qza1 Qz1dd Qz1d0 Qz822 Qzf Qz9c9 Qzc7.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Definition storage_clear_delete_args:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition storage_clear_delete_call:=Call(Some(None,None))(strlit "jdel")storage_clear_delete_args.
Local Definition return_zero:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition delete_tail:=Seq storage_clear_delete_call return_zero.
Local Definition after_lookup:=
match clear_storage with Dec _ _ _ (DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition early_test:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=
match p with Seq(If _ (panLang.Return _) Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition delete_tail_mark(p:prog 64):=
match p with Seq(Call _ f _)(panLang.Return _) => bool_decide(f=strlit "jdel")|_=>false end.

Local Example clear_prefix_checked:
prefix_target lookup_mark [] clear_storage=Some after_lookup /\
prefix_target delete_tail_mark [] on_hit=Some delete_tail /\
arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true /\
arithmetic_read_only(arithmetic_reader 10)early_test=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example after_lookup_shape:after_lookup=Seq early_test on_hit.
Proof. reflexivity. Qed.

Local Example journal_delete_decl:
FLOOKUP guest_table(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_storage_clear_cut {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/
exists caller en last value,reached clear_storage s storage_clear_delete_call caller /\
reached clear_storage s journal_del en /\state_frame en=state_frame caller /\
evaluate(journal_del,en)=(Some(panSem.Return value),last) /\state_frame t=state_frame last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup & Delete & Pure & Guard).
destruct(checked_prefix_path _ _ _ _ Lookup _ _ _ _ _ (reached_root _ _)Run)
as(u & result & Path & At & _ & Suffix).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(v & Full & Frame).
rewrite Run in Full;injection Full as <-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(early_test,u))as[[out|] z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(before_mark_state _ _ _ _ _ Path)as(mid & Prefix & Entry).
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Pure s mid None Code Prefix)as Begin.
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Guard u result (Some(panSem.Return ret))
(path_code _ _ Code _ _ At)Gate)as End.
change(memory_globals (state_frame t)=memory_globals s).
rewrite Frame;change(memory_globals result=memory_globals s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(checked_prefix_path _ _ _ _ Delete _ _ _ _ _ Hit Suffix)
as(caller & stop & Cut & Tail & _ & Exec).
destruct(caller_path_exit_frame _ _ _ _ _ Cut _ _ Exec)as(w & Whole & Same).
rewrite Suffix in Whole;injection Whole as <-.
destruct(returning_sequence storage_clear_delete_call return_zero caller stop ret eq_refl Exec)
as(after & Call & Return).
unfold return_zero in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as <- <-.
pose proof(reached_child _ _ _ _ _ _ Tail (seq_left_run _ _ _))as Seen.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)
as(vs & body & ls & rt & value & last & Args & Look & Body & _ & ->).
assert(Entered:entry_call caller(strlit "jdel")storage_clear_delete_args body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Call]]. }
pose proof(path_code _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+ exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+ now rewrite Frame,Same.
Qed.
End Qz1ece.

Module Qz1ecf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12c Qzd Qz1ecd Qz1ec1 Qz1ec2 Qz1ec8 Qzd6c Qz1e Qze13 Qz118f Qz1170 Qza0 Qza1 Qzd81 Qzf Qz819 Qza01 Qz1ece Qz84f Qz848 Qz118b Qz1189 Qz89e Qz190b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem returning_indexed_storage_clear_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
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
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live & Indexes & Ordered & Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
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
destruct(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)
(returning_indexed_storage_delete_keeps_fields en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live & IndexesLast & OrderedLast & LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+ intros a High;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_high_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Scratch a High).
+ intros a Cell;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_message_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.

Theorem returning_indexed_storage_clear {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End Qz1ecf.

Module Qz1ed0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz505 Qz12c Qzd Qz1e8c Qz1eca Qzb Qzd6c Qz1e Qze13 Qz2ef Qz118f Qz1170 Qza0 Qza1 Qz1dd Qz1d0 Qz7f8 Qz1ecf Qzd81 Qz171c Qzf Qza12 Qza01 Qz84f Qz848 Qzf95 Qz1a0 Qza0c Qz118b Qz1189 Qz89e Qz190b.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Import Qz819.

Theorem returning_indexed_commit_frame {F}(en t:state 64 F)ret(P:state 64 F->Prop):
code en=guest_table ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->
returning_frame_calls commit en P commit_writer ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
exact(Same (state_frame u)(state_frame v)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same (state_frame t)t eq_refl eq_refl eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Same en (state_frame en)eq_refl eq_refl eq_refl Seed)).
Qed.

Theorem returning_indexed_modify_state_commit_with_message {F}(en t:state 64 F)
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
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,contained_word msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Scratch & Message);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Scratch & Message).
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
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.

Theorem returning_indexed_modify_state_commit {F}(en t:state 64 F)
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
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(returning_indexed_modify_state_commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End Qz1ed0.

Module Qz1ed1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12c Qzd Qz1909 Qzb Qzd6c Qz1e Qze13 Qz1170 Qz1ed0 Qzd81 Qzf Qza12 Qza01 Qz84f Qzf95 Qz118b Qz1189 Qz89e Qz9b.

Open Scope N_scope.

Definition separated_account_commit_key tx (key:word 64):=
w2n key+27<=w2n(tx:word 64)+72 \/(w2n heap_limit<=w2n key /\w2n key+20<=dimword 64).

Theorem returning_indexed_commit_with_separated_key {F}(en t:state 64 F)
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
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(returning_indexed_modify_state_commit en t bs pl rows n bo arr tx log builder msg fence first ret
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
End Qz1ed1.

Module Qz1ed2.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz9ad Qz10b6 Qzd Qz118c Qz1e Qz1170 Qzd81 Qzf Qz1a0 Qzdfe Qz118b Qz1189 Qz89e Qz9b.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).

Theorem returning_account_copy_heap_frame {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp (heap_next hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(acct_copy_fresh s t hp ret Map Ptr Hi Run)as(_ & Span & G & Keep).
set(next:=heap_next hp(n2w 56))in *.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite aligned_heap_next_words by
(try exact Al;change(w2n heap_limit)with 2952790016 in Hi;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.

Theorem returning_account_copy_keeps_indexed_tables {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp & old & fresh & warm & Ptr & Align & Hi & _).
exact(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first
hp (heap_next hp(n2w 56)) Layout Indexes Floor Links (returning_account_copy_heap_frame s t hp ret Map Ptr Align Hi Run)).
Qed.
End Qz1ed2.

Module Qz1ed3.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzb Qz89c Qz248 Qz310 Qz957 Qz1dd Qz30f Qz1d0 Qz33f Qzf Qz794.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_name := (strlit "modify_state_commit").

Local Definition commit_body_marker (p:prog 64):bool:=
match p with Seq a (DecCall _ _ f _ (Seq (If _ _ _) (panLang.Return _))) =>
invokes_name (strlit "set_account") a && bool_decide(f=strlit "acct_is_empty")
| _=>false end.

Local Definition transfer_commit key account (p:prog 64):bool:=
match p with panLang.Call (Some(None,None)) f [Var Local k;Var Local v] =>
bool_decide(f=commit_name) && bool_decide(k=key) && bool_decide(v=account)
| _=>false end.

Local Definition sender_commit:=transfer_commit(strlit "sender")(strlit "s").
Local Definition recipient_commit:=transfer_commit(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](Qz957.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name commit_name p &&negb(sender_commit p ||recipient_commit p).
Local Definition commit_parent mark (p:prog 64):bool:=
match p with Seq a b=>mark a &&negb(mark b)|_=>false end.

Local Example commit_origins_checked:
origins_checked commit_body_marker no_origin (fun f=>bool_decide(f=commit_name)) /\
excludes_site(disallowed_parent commit_body_marker no_origin)(fun _=>true)move=true /\
forallb(excluded_entry other_commit transfer_callee)(functions guestAst)=true /\
excludes_site other_commit transfer_callee move=true /\
origins_checked sender_commit (commit_parent sender_commit) no_origin /\
excludes_site(disallowed_parent sender_commit (commit_parent sender_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent sender_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "sender")(commit_parent sender_commit)transfer_callee move=true /\
origins_checked recipient_commit (commit_parent recipient_commit) no_origin /\
excludes_site(disallowed_parent recipient_commit (commit_parent recipient_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent recipient_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "recipient")(commit_parent recipient_commit)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_decl:
FLOOKUP guest_table commit_name=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma commit_operands key account site args:transfer_commit key account site=true ->
calls_here site commit_name args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold transfer_commit in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.

Local Lemma commit_binds_key {F}(s:state 64 F)operand account key ls rt:
code s=guest_table ->has_word s operand key ->
Qz1d0.entry_call s commit_name[Var Local operand;Var Local account]commit ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as <-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Local Lemma reached_commit_parent {F}(en caller:state 64 F)mark site:
origins_checked mark (commit_parent mark) no_origin ->
excludes_site(disallowed_parent mark (commit_parent mark))(fun _=>true)move=true ->mark move=false ->
code en=guest_table ->reached move en site caller ->mark site=true ->
exists p,reached move en p caller /\commit_parent mark p=true.
Proof.
intros(Decl & Parents)Root Off Code At Mark.
destruct(reached_incoming mark (commit_parent mark) no_origin Decl Parents move en caller site
Code Root Off At Mark)as(p & s & Visit & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[commit_parent]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold commit_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem transfer_commit_reads_its_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->has_word en(strlit "sender")sender ->
has_word en(strlit "recipient")recipient ->reached move en commit seen ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl & Parents) & Root & Only & InRoot &
SenderOrigin & SenderRoot & StableSender & ScopedSender &
RecipientOrigin & RecipientRoot & StableRecipient & ScopedRecipient).
destruct(reached_incoming commit_body_marker no_origin (fun f=>bool_decide(f=commit_name))
Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)
as(site & caller & At & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name commit_name site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(excluded_reach _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
destruct(sender_commit site)eqn:From.
- rewrite(commit_operands _ _ _ _ From Call)in Entry.
left;refine(commit_binds_key caller (strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(reached_commit_parent en caller sender_commit site SenderOrigin SenderRoot eq_refl Code At From)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "sender")(commit_parent sender_commit)transfer_callee
StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:recipient_commit site=true)by(destruct(recipient_commit site);[reflexivity|discriminate Safe]).
rewrite(commit_operands _ _ _ _ To Call)in Entry.
right;refine(commit_binds_key caller (strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(reached_commit_parent en caller recipient_commit site RecipientOrigin RecipientRoot eq_refl Code At To)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "recipient")(commit_parent recipient_commit)transfer_callee
StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End Qz1ed3.

Module Qz1ed4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qz1ed1 Qzb Qz1ed2 Qzd6c Qz1e Qze13 Qz959 Qz2ef Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qzf Qz1197 Qza01 Qz84f Qz1e2 Qz190b Qz1ed3.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Local Example transfer_writers_checked:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem indexed_transfer_commit_frame {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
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
destruct(returning_indexed_commit_with_separated_key z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) High).
Qed.

Theorem returning_indexed_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(indexed_transfer_commit_frame en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret
M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.

Theorem indexed_transfer_prefix {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall p args,calls_here p(strlit "get_account")args ->
preserves_invocation move_body en R p(strlit "get_account")args) ->
reached move_body en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(returning_transfer_prefix en caller site R Map Ready _
(fun p Good=>returning_sender_store_keeps_indexes en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)
_ At Mark).
- intros s t;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+ apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+ apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "acct_copy")args body ls rt r (proj1 Ms)
(proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
destruct(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)as(Layout & Indexes & Floor & Links).
exact(returning_account_copy_keeps_indexed_tables z t bs pl rows n bo arr tx log builder msg fence first
ret Ms Layout Indexes Floor Links Run).
+ apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "modify_state_commit")args body ls rt r (proj1 Ms)
(proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(returning_indexed_transfer_commit en z t bs pl rows n bo arr tx log builder msg fence first
sender recipient ret Map
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Qz1ed4.

Module Qz1ed5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1193 Qz163 Qz505 Qz2c1 Qz12c Qzd Qzb Qz118c Qz1e Qzc58 Qz2ef Qza0 Qza1 Qz1dd Qz1d0 Qz822 Qzf Qz1197 Qz170 Qz1a0 Qzdfe Qz1e2 Qz1194 Qzc7 Qz9b.

Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_receiver_balance_frame {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
Qed.
End Qz1ed5.

Module Qz1ed6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qz1ed1 Qzb Qz1ed5 Qz1ed4 Qzd6c Qz63c Qz1d1 Qz1e Qze13 Qz2ef Qz311 Qz95a Qza1 Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qza01 Qz84f Qz1e2.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.
End Qz1ed6.

Module Qz1ed7.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qz9a8 Qzd80 Qz12c Qzd Qz1ed1 Qzb Qz1185 Qz116f Qz1bd Qz1e Qz1170 Qzf2c Qza0 Qza1 Qzf0f Qzd81 Qz171c Qz1188 Qz1ec7 Qzf Qz1197 Qz819 Qza12 Qz848 Qzf95 Qz1a0 Qza0c Qz118b Qz1189 Qz1182 Qz89e Qze32.

Open Scope N_scope.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma linked_transaction_read_from_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_transaction_field s tx account_reads ->linked_account_reads s tx.
Proof.
intros Tables (hp & row & Ptr & Field & Linked).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_reads(table_address row)Tables read_row Field)
as(h & actual & Heap & _ & Address & (Slot & Width & _) & Ready & _).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.

Theorem indexed_transaction_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables & (Read & Block) & Floor & Links).
destruct Read as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_mark_read s t 8 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en tx(record_offset account_reads)=Word(table_address row)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(returning_transaction_key_set_keeps_fields_and_regions en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field (truncate_row_frame s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New & Cells & Kept & Regions).
assert(Layout:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_msg_state_frame fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
{ intros spec Member;exact(linked_transaction_field_data fin t tx spec(f_equal (@memory_globals F)Exit)
(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+ exact(linked_transaction_read_from_layout t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+ exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+ apply(transaction_field_floor_frame en t tx OrderE);intros spec Member.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell en tx(record_offset spec)).
rewrite Exit;exact(Cells _ (field_fit spec Member)).
+ exact LinksT.
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End Qz1ed7.

Module Qz1ed8.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qzd80 Qz84d Qz12c Qze6d Qzd Qzb Qz9a9 Qz96 Qz1185 Qz116e Qz1ed7 Qz1bd Qz1e Qze02 Qzc45 Qza0 Qza1 Qzf0f Qzf12 Qzdff Qzd81 Qz171c Qzf Qz819 Qz1197 Qza12 Qz848 Qzf95 Qz1a0 Qza0c Qz118b Qzd7b Qz1189 Qz89e Qze6a Qze32.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address item) ->reusable_instance_ready s hp item ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address peer) ->
reusable_instance_ready s hp peer ->apart_from(instance_segments peer)item.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Hp Fld BlockItem Member Slot TxItem.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block MemberBlock)
as(pre & selected & post & Old & ((_ & Cell) & _)).
destruct(row_binding_member s tx _ fresh spec Tx Member)
as(earlier & kept & later & Fresh & ((_ & Other) & _)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(gas_cell s bs 72=Word(table_address selected))in Cell.
assert(First:selected=item).
{ apply(reusable_address_unique s hp hp selected item (proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(reusable_address_unique s hp hp kept peer (proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj (map table_address old)(map table_address fresh)Unique(table_address item)
(in_map table_address old item Selected)ltac:(rewrite Equal;exact(in_map table_address fresh peer Kept))).
Qed.

Theorem indexed_block_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables & (_ & Block) & Floor & Links).
destruct Block as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_block_mark s t bs (table_address row)ret (proj1 Map)Bs Slot Run)
as(en & fin & value & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en bs 72=Word(table_address row)).
{ change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(RowE:truncate_row en hp row)by(exact(truncate_row_frame s en hp row Entry Linked)).
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(runtime_set_with_key en fin bs pl rows n bo arr tx log builder msg fence first
block_fields account_index_table row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop & target & Next & Span & Address & Size & New & TablesF & Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
assert(Cells:forall off,off+8<=72 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->linked_transaction_field fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h & peer & H & Peer & Row).
unfold heap_ptr_at in PtrE,H;rewrite PtrE in H;injection H as <-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(widen_truncate_row fin hp stop peer (proj1 Span)).
apply(truncate_row_segments en fin hp peer Row Domain Byte).
assert(Apart:apart_from(instance_segments peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base & W & Wide & Contents).
destruct(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment en fin hp row addr(n2w 1)value (proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell). }
assert(BlockF:linked_block_index fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold gas_cell;rewrite(Keep bs 80).
+ exact Field.
+ left;left;left;split;reflexivity.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(indexed_transfer_tables_same_data fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Exit)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(conj TablesF(conj(conj(linked_transaction_read_from_layout fin bs pl rows n bo arr tx log builder msg fence first
TablesF (LinksF (Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(transaction_field_floor_frame en fin tx OrderE(fun spec Member=>Cells _ (field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End Qz1ed8.

Module Qz1ed9.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz9a8 Qzd80 Qz2c1 Qz9cc Qzd77 Qzd Qz1ed1 Qzb Qz1ed8 Qz1ed7 Qz1bd Qz1e Qz1abb Qzea8 Qz2ef Qza0 Qza1 Qzd0f Qz1d0 Qz171c Qzf Qz819 Qz1197 Qza12 Qzf95 Qz1a0 Qza0c Qze32.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation block_mark := (function_body guestFn_record_pre_state_read).

Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.

Local Lemma frame_keeps_indexes (s t:state 64 F):
state_frame t=state_frame s ->R s ->R t.
Proof.
intro Frame;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Frame)(f_equal (@memaddrs 64 F)Frame)(f_equal (@be 64 F)Frame)).
Qed.

Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Owned:forall (s:state 64 F),R s ->forall a,tracked a ->
exists b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len /\contained_word b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
R t /\forall a,tracked a ->memory t a=memory s a.

Local Lemma tracked_kept(s t:state 64 F):
R s ->(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a) ->
forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b & len & Region & Cell).
exact(Frame b len a Region Cell).
Qed.

Local Lemma frame_keeps_tracked (s t:state 64 F):
state_frame t=state_frame s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.

Local Lemma returning_indexed_block_lookup s t ret:
reached root start block_lookup_tail s ->R s ->has_word s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(block_lookup_frame_reached_read root start s t addr ret At
(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark & marked & before & last & value &
AtMark & Entry & Key & Write & ReadEntry & _ & AtRead & Read & Exit)].
- exact(conj(frame_keeps_indexes s t Same Live)(frame_keeps_tracked s t Same)).
- pose proof(frame_keeps_indexes s mark Entry Live)as Rm.
destruct(indexed_block_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr value (path_mapped _ _ _ _ Map AtMark)Rm Key (fun hp row=>BlockKey mark hp row AtMark Rm)Write)
as(Updated & KeepMark).
destruct(Witness before last ret AtRead(frame_keeps_indexes marked before ReadEntry Updated)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track.
rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(frame_keeps_tracked marked before ReadEntry a Track), (tracked_kept mark marked Rm KeepMark a Track).
exact(frame_keeps_tracked s mark Entry a Track).
Qed.

Theorem returning_indexed_optional_with_frame s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(returning_sequence (mark_read_call 8 "addr") (after_account_mark optional) s t ret eq_refl Run)
as(u & Mark & Tail).
destruct(indexed_transaction_account_mark_with_frame s u bs pl rows n bo arr tx log builder msg fence first addr
Ms Live Ptr (fun hp row=>TxKey s hp row Live)Mark)as(Ru & KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u addr Ptr Mark)as Au.
destruct(optional_mark_branches _ _ u t addr ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- split;[exact(frame_keeps_indexes u t Same Ru)|].
intros a Track;rewrite(frame_keeps_tracked u t Same a Track).
exact(tracked_kept s u Live KeepFirst a Track).
- pose proof(frame_keeps_indexes u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(state_frame mark));rewrite Entry;exact Mu. }
destruct(indexed_transaction_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr Mm Rm AddrM (fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked & KeepSecond).
destruct(returning_indexed_block_lookup marked last value
AtBlock Rmarked (account_mark_keeps_bindings mark marked addr AddrM MarkM)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track;rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(tracked_kept mark marked Rm KeepSecond a Track), (frame_keeps_tracked u mark Entry a Track).
exact(tracked_kept s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.

Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.

Theorem returning_indexed_optional_account s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(returning_indexed_optional_with_frame root start bs pl rows n bo arr tx log builder msg fence first addr
(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a [].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a []].
Qed.
End OptionalAccount.
End Qz1ed9.

Module Qz1eda.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz9cc Qz84d Qz12c Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed9 Qz1886 Qz1bd Qz1e Qz95b Qz9f8 Qz2ef Qz7ca Qzd78 Qzf0f Qz1d0 Qz1e3 Qzd81 Qz171c Qz1199 Qzf Qz819 Qz1197 Qza12 Qz15 Qz848 Qzf95 Qz1a0 Qza0c Qzd7b Qze32 Qz9b.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).

Definition separated_block_account_key(bs addr:word 64):=
w2n addr+27<=w2n bs+80 \/(w2n heap_limit<=w2n addr /\w2n addr+20<=dimword 64).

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

Theorem returning_initialized_indexed_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start optional s ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->separated_block_account_key bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(TxRange:separated_account_commit_key tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(returning_indexed_optional_account optional s bs pl rows n bo arr tx log builder msg fence first addr
Ms _ _ _ s t ret (reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(table_address row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.

Import Qz1bd Qz171c Qz819.

Theorem returning_initialized_indexed_optional_with_message input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
reached Qz15.entry_call start optional s ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
R s ->w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->
(forall u hp row,R u ->heap_ptr_at u hp ->leaf_table_slot u tx 8(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
(forall u hp row,reached optional s (function_body guestFn_record_pre_state_read)u ->
R u ->heap_ptr_at u hp ->leaf_table_slot u bs 72(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(returning_indexed_optional_with_frame optional s bs pl rows n bo arr tx log builder msg fence first addr
(contained_word msg 176) Ms TxKey BlockKey _ _ s t ret (reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold contained_word in *;lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables_and_message input ctxt initial k u v lower
bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qz1eda.

Module Qz1edb.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzb Qz89c Qz248 Qz310 Qz459 Qz509 Qz957 Qza0 Qz1dd Qz30f Qz1d0 Qz33f Qzf Qz1e2.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Definition read_site f b key (p:prog 64):bool :=
match p with DecCall x One n [Var Local k] _ =>
bool_decide(x=b) && bool_decide(n=f) && bool_decide(k=key)
| _=>false end.

Local Definition sender_site := read_site get (strlit "s") (strlit "sender").
Local Definition recipient_site := read_site get (strlit "r") (strlit "recipient").

Local Definition account_wrapper (p:prog 64):bool :=
read_site get_optional (strlit "a") (strlit "addr") p &&
match p with DecCall _ _ _ _ (Seq (If _ call _) (panLang.Return _)) =>
invokes_name (strlit "acct_empty") call
| _=>false end.

Local Definition optional_reader (p:prog 64):bool :=
match p with Seq (panLang.Call _ f [panLang.Load One (Op asm.Add [Var Global x;Const off]);Var Local k;Const one])
(DecCall _ _ g [panLang.Load One (Op asm.Add [Var Global y;Const next]);_] _) =>
bool_decide(f=strlit "htab_set") && bool_decide(g=strlit "htab_get") &&
bool_decide(y=strlit "ts") && bool_decide(next=n2w 16) &&
bool_decide(x=strlit "ts") && bool_decide(off=n2w 8) &&
bool_decide(k=strlit "addr") && bool_decide(one=n2w 1)
| _=>false end.

Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](Qz957.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition unexpected_read p :=
(invokes_name get_optional p && negb(account_wrapper p)) ||
(invokes_name get p && negb(sender_site p || recipient_site p)).

Local Definition sender_tail :=
match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Local Example read_origins_checked:
origins_checked optional_reader no_origin (fun f=>bool_decide(f=get_optional)) /\
origins_checked account_wrapper no_origin (fun f=>bool_decide(f=get)) /\
excludes_site(disallowed_parent optional_reader no_origin)(fun _=>true)move=true /\
excludes_site(disallowed_parent account_wrapper no_origin)(fun _=>true)move=true /\
forallb(excluded_entry unexpected_read transfer_callee)(functions guestAst)=true /\
excludes_site unexpected_read transfer_callee move=true /\
forallb(excluded_entry sender_site transfer_callee)(functions guestAst)=true /\
excludes_site sender_site transfer_callee sender_tail=true /\
transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma invokes_calls f site args:calls_here site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[calls_here];try contradiction;intros[-> _];apply bool_decide_spec;reflexivity.
Qed.

Local Lemma read_operands f b key p args:
read_site f b key p=true ->calls_here p f args ->
exists tail,p=DecCall b One f[Var Local key]tail /\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[read_site calls_here];intros Pass [-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.

Local Lemma initial_sender {F}(en caller:state 64 F)site:
code en=guest_table ->reached move en site caller ->sender_site site=true ->site=move /\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_ & _ & _ & _ & _ & _ & Closed & Tail & Get).
destruct(reach_first _ _ _ _ Visit)as[(-> & ->)|(? & ? & Step & Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:Qz1d0.entry_call en get _ _ _ _|-_ =>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe
end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.

Theorem transfer_account_read_origin {F}(en on:state 64 F)p:
code en=guest_table ->reached move en p on ->account_wrapper p=true ->
exists site caller args ls rt,reached move en site caller /\calls_here site get args /\
Qz1d0.entry_call caller get args account ls rt /\p=account /\on=set_locals ls(dec_clock caller) /\
((caller=en /\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_ & (DeclGet & ParentsGet) & _ & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming account_wrapper no_origin (fun f=>bool_decide(f=get)) DeclGet ParentsGet
move en on p Code RootGet eq_refl AtOp Wrapper)
as(site & caller & AtRead & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & E & Lookup & Tick).
pose proof(mapped_body caller _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ AtRead) Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold unexpected_read in Safe;rewrite(invokes_calls _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(initial_sender en caller site Code AtRead Sender)as(_ & ->).
destruct(read_operands _ _ _ _ _ Sender Call)as(_ & _ & ->);left;auto.
- assert(Recipient:recipient_site site=true)
by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(read_operands _ _ _ _ _ Recipient Call).
Qed.

Theorem transfer_optional_read_origin {F}(en seen:state 64 F):
code en=guest_table ->reached move en optional seen ->
exists site caller args ls rt op_ls op_rt,
reached move en site caller /\
calls_here site get args /\
Qz1d0.entry_call caller get args account ls rt /\
Qz1d0.entry_call (set_locals ls(dec_clock caller)) get_optional
[Var Local(strlit "addr")] optional op_ls op_rt /\
seen=set_locals op_ls(dec_clock (set_locals ls(dec_clock caller))) /\
((caller=en /\ args=[Var Local(strlit "sender")]) \/
exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\
args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp & ParentsOp) & (DeclGet & ParentsGet) &
RootOp & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming optional_reader no_origin (fun f=>bool_decide(f=get_optional)) DeclOp ParentsOp
move en seen optional Code RootOp eq_refl Visit eq_refl)
as(p & on & AtOp & _ & [Off|(f & xs & ols & ort & Name & CallOp & EnterOp & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold unexpected_read in Form;rewrite(invokes_calls _ _ _ CallOp)in Form.
assert(Wrapper:account_wrapper p=true).
{ destruct(account_wrapper p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:read_site get_optional(strlit "a")(strlit "addr")p=true).
{ unfold account_wrapper in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(read_operands _ _ _ _ _ Mark CallOp)as(_ & _ & Args);exact Args.
}
subst xs.
destruct(transfer_account_read_origin en on p Code AtOp Wrapper)as(site & caller & args & ls & rt & AtRead & Call & Entry & -> & -> & Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End Qz1edb.

Module Qz1edc.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz9ad Qz10b6 Qzd Qz1e Qz959 Qz2ef Qz95a Qzf2c Qz1d0 Qz489 Qzdff Qzd81 Qzf Qz1a0 Qz1e2 Qz9b.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).




Local Example copy_decl:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
evm_quiet_fn(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1edc.

Module Qz1edd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1edc Qz1ac0 Qzd Qzb Qz248 Qz45e Qz1e Qz957 Qz959 Qz2ef Qz95a Qzf2c Qz1dd Qz30f Qz1d0 Qz489 Qz1191 Qzd81 Qzf Qz794 Qz1196 Qz1e3 Qz15 Qz1e2.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation account_body := (function_body guestFn_get_account).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Definition transfer_callees:=Eval vm_compute in call_closure 5000 [](Qz957.callees move_body).
Local Definition in_transfer f:=existsb(fun k=>bool_decide(k=f))transfer_callees.

Local Example recipient_binding_checked:
forallb(excluded_entry recipient_account_site in_transfer)(functions guestAst)=true /\
scoped_slot(strlit "recipient")recipient_account_site in_transfer move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem transfer_recipient_keeps_its_key {F}(en caller:state 64 F)site key:
code en=guest_table ->reached move_body en site caller ->recipient_account_site site=true ->
has_word en(strlit "recipient")key ->has_word caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold has_word.
rewrite(scoped_slot_sound (strlit "recipient")recipient_account_site in_transfer
(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.




Local Opaque evaluate.
End Qz1edd.

Module Qz1ede.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzb Qz1abb Qza0 Qz1dd Qz1d0 Qzf2c Qz1186 Qz116f Qzdff Qzd81 Qzf Qz1edb Qz1edd.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Example read_declarations:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\
FLOOKUP guest_table get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma scalar_account_binding {F}(s:state 64 F) f body read_key key ls rt:
code s=guest_table ->
FLOOKUP guest_table f=Some([(strlit "addr",One)],(body,One)) ->
has_word s read_key key ->Qz1d0.entry_call s f[Var Local read_key]body ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key (vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem transfer_optional_table_rows {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:
let R:=fun s=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first in
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->R en ->account_key_phase true en tx sender ->
(forall caller tail,reached move en (DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->
exists key,has_word caller(strlit "recipient")key /\R caller /\account_key_phase true caller tx key) ->
exists key,R seen /\account_key_phase true seen tx key /\has_word seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
set(s:=set_locals op_ls(dec_clock a))in *.
assert(Same:state_frame s=state_frame caller)by reflexivity.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
Qz1d0.entry_call caller get[Var Local operand]account ls rt ->
R caller ->account_key_phase true caller tx key ->
R s /\account_key_phase true s tx key /\has_word s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(runtime_msg_state_frame caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+ destruct Phase as[(Linked & Lo & Hi)|Heap].
* left;exact(conj(account_reads_frame caller s tx Same Linked)(conj Lo Hi)).
* right;exact(heap_account_read_frame true caller s tx key Same Heap).
+
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call) Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- exists sender;exact(Handoff (strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key & Addr & Tables & Phase).
exists key;exact(Handoff (strlit "recipient")key Addr Entry Tables Phase).
Qed.

Theorem transfer_getter_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en account seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_account_read_origin en seen account Code Visit eq_refl)as(site & caller & args & ls & rt & At & Here & Enter & _ & -> & Role).
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(scalar_account_binding en get account (strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(scalar_account_binding caller get account (strlit "recipient")recipient ls rt (path_code _ _ Code _ _ At)(proj1 read_declarations)
(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.

Theorem transfer_optional_read_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
Qz1d0.entry_call caller get[Var Local operand]account ls rt ->
has_word (set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(Handoff (strlit "sender")sender Sender Entry).
- right;apply(Handoff (strlit "recipient")recipient);[|exact Entry].
exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient).
Qed.
End Qz1ede.

Module Qz1edf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate.

Theorem indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz15.entry_call start move en ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
calls_here site get args ->preserves_invocation move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(quiet_call_finishes_as_return s t get args body ls rt r Code (proj2 get_declaration)Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(returning_account_keeps_indexed_tables input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first
D Root Entered
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)
Sponge _ Run).
intros u v value Visit Ready Read.
destruct(transfer_optional_read_address en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first sender D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge From SenderRange Read).
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first recipient D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge To RecipientRange Read).
Qed.

Theorem initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower site caller
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz15.entry_call start move en ->R en ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer
Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ intros addr [Older|High];[left;lia|right;exact High]. }
exact(indexed_transfer_prefix en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient
(path_mapped _ _ _ _ Map Root)Live Sender Recipient (Range _ SenderRange)(Range _ RecipientRange)
Order Buffer Before After Log Cap
(fun p args Here=>indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower p args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End Qz1edf.

Module Qz1ee0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1edf Qz1abb Qz1170 Qz116f Qz1186 Qz1180 Qzf26 Qzd80 Qz118b Qz848 Qzf2c Qz1bd Qza0c Qz819 Qz1a0 Qz1edd Qzd81 Qza12.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Lemma indexed_account_phase {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
separated_block_account_key bs addr ->account_key_phase true s tx addr.
Proof.
intros (Layout & (Read & _) & Floor & Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
destruct Read as(hp & row & H & Slot & Ready & Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold heap_read_key,first_read_key,relative_table_key;left;rewrite Width.
pose proof(Floor (Build_record_table 8 20 24 32)(table_address row)
(or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem initialized_transfer_optional_rows input ctxt initial k en fin outcome lower seen
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz15.entry_call start move en ->R en ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en (function_body guestFn_get_account_optional) seen ->
exists addr,runtime_message_tables seen bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true seen tx addr /\has_word seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as Code.
apply(transfer_optional_table_rows en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender
(proj1 Live)(indexed_account_phase en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)|].
pose proof(initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower _ caller
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(indexed_account_phase caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End Qz1ee0.

Module Qz1ee1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz10b5.
Import Qzd Qz1ed1 Qzb Qz1ed5 Qz1ed4 Qzd6c Qz63c Qz1d1 Qz1e Qze13 Qz2ef Qz311 Qz95a Qza1 Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qza01 Qz84f Qz1e2.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qz10b6 Qz1ed2 Qz1196 Qz1195 Qzdfe Qz1a0 Qz9b Qz12dc Qz959 Qz483.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzdaa Qza0.
Local Opaque guest_table.
Theorem returning_transfer_observed {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(returning_receiver_balance_frame s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qz1ee1.

Module Qz1ee2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Qz1edf Qz1ee0 Qz1ee1 Qz118c Qz12dc Qz1abb Qz1e56 Qz95b Qz9cc Qza1 Qza0.
Import Parameters.
Theorem initialized_indexed_move_high input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz15.entry_call start move en ->R en ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
scratchStart<=w2n a ->returning_witness_read_cell move en a ->R fin /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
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
+ now rewrite(Upper a High).
- intros site args Here x body ls rt r y At (Tables & Word) Enter Run Flow;split.
+ exact(indexed_transfer_get_account_invocation input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first
sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+ pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
assert(Optional:returning_optional_account_cell_from move en a).
{ intros u last rv Seen Read.
destruct(initialized_transfer_optional_rows input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)
as(key & Ready & Phase & Addr).
exact(returning_optional_account_high move en u last key rv a bs pl rows n bo arr tx log builder msg fence first
M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(initialized_scoped_get_account_keeps_high input ctxt initial k move en (set_locals ls(dec_clock x)) y v a D Root Optional
(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) High Run) Word).
- intros u last rv Seen (Ready & Word) Run.
destruct(indexed_transfer_commit_frame en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Range _ SenderRange)(Range _ RecipientRange) Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Qz1ee2.

Module Qz1ee3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz12c Qzd Qzb Qz1e Qz2ef Qz375 Qz118d Qza1 Qz1dd Qz30f Qz1d0 Qzf.

Local Lemma loaded_message_field {F}(s:state 64 F)msg offset value:
has_word s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->
gas_cell s msg offset=panSem.Word value ->
eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(increment_eval _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold gas_cell in Cell;rewrite Cell;reflexivity.
Qed.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_addresses {F}(en caller:state 64 F)site args body ls rt ev msg from dst:
mapped en ->reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->
gas_cell en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 16)%w ->gas_cell en msg 16=panSem.Word from ->
memaddrs en(msg+n2w 32)%w ->gas_cell en msg 32=panSem.Word dst ->
Qz1d0.entry_call caller(strlit "move_ether")args body ls rt ->
let entry:=set_locals ls(dec_clock caller)in
body=function_body guestFn_move_ether /\memory_globals entry=memory_globals en /\
has_word entry(strlit "sender")from /\has_word entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(prologue_move_memory en caller site args(proj1 Map)At Called)as Same.
pose proof(prologue_move_operands en caller site args(proj1 Map)At Called)as ->.
assert(Loc:has_word caller(strlit "msg")msg).
{ exact(prologue_move_message en caller site _ msg(proj1 Map)At Called
(prologue_loads_message _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(loaded_message_field _ msg 16);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(loaded_message_field _ msg 32);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
destruct Enter as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite A,B in Args.
destruct(eval caller(Var Local(strlit "v")))as[value|]in Args;[injection Args as <-|discriminate].
destruct prologue_move_decl as(amount & Decl).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end.
2:discriminate Lookup.
injection Lookup as <- <- _.
split;[reflexivity|split;[exact Same|]].
unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qz1ee3.

Module Qz1ee4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz468 Qz9cc Qzd Qz788 Qz309 Qz248 Qz469 Qz306 Qz463 Qz459 Qz46c Qz462 Qz1e Qz957 Qzb0 Qz464 Qz375 Qz1dd Qz1d0 Qzf Qzefe Qz1192 Qz15 Qz45c Qz9b.

Open Scope N_scope.

Import Qz13d1.

Import Qz87a Qz45f Qz84e Qz26 Qz858 Qz9f8 Qz7ca Qz13d0 Qz1e3.

Theorem returning_prologue_witness_separate input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start prologue en ->
reached prologue en after_block_read s ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
pose proof(Qz45f.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(prologue_witness_scratch_cap en s (w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(reached_account_witness_heap start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D)as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(reached_witness_high_cell input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp (proj2 Range) Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End Qz1ee4.

Module Qz1ee5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd80 Qz505 Qz12c Qzd Qz17be Qz17c4 Qzb Qz248 Qz1b8 Qz96 Qz1e Qz957 Qzd5 Qz959 Qz2ef Qz95a Qza0 Qza1 Qz1dd Qz30f Qzec4 Qz1d0 Qz489 Qzf12 Qzd81 Qz1188 Qzf Qz819 Qza12 Qza01 Qz84f Qz848 Qz1a0 Qz1e2 Qz89e Qz9b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_clear_storage_mark_keeps_transaction_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret off:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
off+8<=72 ->gas_cell t tx off=gas_cell s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Hi0 & Bs & Tx & Fence & Msg & First & Block & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low & Width & End).
subst tab;unfold gas_cell.
apply(reusable_set_segment s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(apart_as_segments _ _)Apart tx 72 Own).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qz957.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem outer_table_field_at_storage_delete {F}(en s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n tx ->
(forall z,reached clear_storage en table_set z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first) ->
(forall z,reached clear_storage en sk_make z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) ->
reached clear_storage en journal_del s ->
gas_cell s tx 32=gas_cell en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp & xs & ys & zs & Ptr & Align & Hi & Bs & Tx & Fence & Msg & First & _).
pose proof(w2n_lt hp);lia. }
destruct(clear_storage_delete_reached_caller en s (proj1 Map)Visit)
as(site & caller & At & Mark & Entry).
set(P:=fun z:state 64 F=>gas_cell z tx 32=gas_cell en tx 32).
assert(Same:forall u v,memory_globals v=memory_globals u ->P u ->P v).
{ intros u v Data Old;unfold P,gas_cell in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Before:P caller).
{ refine(reached_prefix_sound delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en site caller (proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(returning_clear_storage_mark_keeps_transaction_cell en z v bs pl rows n bo arr tx
log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v (block_key_address bs)ret Code (Key z AtBody)
ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
unfold P,gas_cell;rewrite Words.
* exact Live.
* right;rewrite frame_slot_offset by lia;lia. }
change(gas_cell(state_frame s)tx 32=gas_cell en tx 32);rewrite Entry;exact Before.
Qed.
End Qz1ee5.

Module Qz1ee6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7f8 Qz1d0 Qza0 Qza1 Qz505 Qz1dd Qzf Qzd.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Definition returning_account_write_cells {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=set_body \/body=delete_storage_body) ->reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.

Theorem returning_modify_state_commit_frame {F} root(start s t:state 64 F)a ret:
code start=guest_table ->returning_account_write_cells root start a ->
reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl & StorageDecl & DestroyDecl).
assert(Leaf:returning_frame_calls root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup;
[rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup|injection Lookup as <- _ _|discriminate Lookup];
unfold P in *;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _ (or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _ (or_intror eq_refl)At Eval);exact Before. }
assert(Commit:returning_frame_calls root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control root start P Code(fun _=>false)account_writes Leaf
ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)
u v _ At Eval Logic.I Before).
- pose proof(path_code _ _ Code _ _ At)as Cu.
pose proof(arithmetic_reader_sound 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in *;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(checked_normal_frame_control root start P Code(fun _=>false)commit_calls Commit
ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)
s t _ Visit Run Logic.I eq_refl).
Qed.

Import SourceSemantics Parameters.
Import Qz15 Qz45f Qz1e Qz26 Qz2ef Qz84f Qz850 Qz256 Qz1e2 Qz1e3.




















Local Transparent guest_table.
End Qz1ee6.

Module Qz1ee7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz505 Qz12c Qzd Qz1e8c Qz1ec1 Qz1ee5 Qzb Qz1b8 Qzd6c Qz1e Qzd5 Qz2ef Qza0 Qza1 Qz1dd Qz1d0 Qz7f8 Qzd81 Qz1e3 Qzf Qza01 Qz84f Qz1e2 Qz1ee6 Qz9b.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation set_account := (function_body guestFn_set_account).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Definition journal_binding {F}(s:state 64 F)log:Prop:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Definition storage_clear_tables {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
R s /\(forall z,reached clear_storage s table_set z ->R z) /\
(forall z,reached clear_storage s storage_key z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) /\
(forall z,reached clear_storage s journal_del z ->R z /\journal_binding z log).

Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition is_jdel f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||is_jdel f.

Local Example commit_high_control:
checked_frame_control(fun _=>false)clear_callee clear_storage=true /\
checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_high_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Theorem returning_clear_storage_keeps_high_cell {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped s ->storage_clear_tables s R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map (Layout & Marks & Key & Deletes) Before After Buffer High Run.
pose proof Layout as(hp & xs & ys & zs & H & Al & Hi & Bs & Tx & Fence & Msg & First & _ & Ts & _).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl & KeyDecl & DeleteDecl & _).
assert(Callees:returning_frame_calls clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
pose proof(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(returning_clear_storage_mark_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(storage_key_range u v (block_key_address bs)value Code (Key u Visit)
ltac:(pose proof(w2n_lt hp);lia)Eval)as(_ & Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with (w2n heap_limit)in High;lia].
- unfold is_jdel in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables & Log & Cap).
pose proof(outer_table_field_at_storage_delete s u bs pl rows n bo arr tx log builder msg fence first
Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(returning_clear_storage_delete_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(checked_normal_frame_control clear_storage s P (proj1 Map)(fun _=>false)clear_callee
Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)
s t _ (reached_root _ _)Run Logic.I eq_refl).
Qed.

Definition commit_layout_sites {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
(forall u,reached commit en journal_set u ->R u /\journal_binding u log) /\
(forall u,reached commit en clear_storage u ->storage_clear_tables u R bs log).

Theorem returning_commit_keeps_high_cell_from_tables {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped en ->commit_layout_sites en R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros R Map (Journal & Clear) Before After Buffer High Run.
refine(returning_modify_state_commit_frame commit en en t a ret (proj1 Map) _ (reached_root _ _)Run).
intros body u v value [->| ->] Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:returning_frame_calls set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables & Log & Cap).
change(memory z a=memory u a).
rewrite(returning_commit_jset_keeps_high_cell en s z bs pl rows n bo arr tx log builder msg fence
first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(checked_normal_frame_control set_account u P (path_code _ _ (proj1 Map) _ _ Visit)
(fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)
u v _ (reached_root _ _)Eval Logic.I eq_refl).
- exact(returning_clear_storage_keeps_high_cell u v bs pl rows n bo arr tx log builder msg fence
first value a (path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End Qz1ee7.

Module Qz1ee8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9cc Qzd Qz788 Qzb Qz26 Qz1ee7 Qzd6c Qz1e Qz95b Qz1b49 Qz1abb Qz2ef Qz7ca Qz1b4a Qz375 Qz1ee4 Qz1dd Qz30f Qz1d0 Qzd81 Qza01 Qz1e3 Qzf Qz15 Qz1e2 Qz1e56.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Definition reached_transfer_table_frames {F}(en:state 64 F):Prop:=
(forall s t value,
reached move_body en commit s ->
evaluate(commit,s)=(Some(panSem.Return value),t) ->
exists bs pl rows n bo arr tx log builder msg fence first,
commit_layout_sites s
(fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first)bs log /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\w2n(block_key_address bs)+64<=w2n tx) /\
(forall s t value,
reached move_body en optional_body s ->
evaluate(optional_body,s)=(Some(panSem.Return value),t) ->
exists key bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true s tx key /\has_word s(strlit "addr")key).

Definition reached_prologue_transfer_table_frames {F}(en:state 64 F):Prop:=
forall move,reached prologue en move_body move ->reached_transfer_table_frames move.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_scopes_from_table_frames input ctxt initial k en r fin a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->
lower<=clock fin ->scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->
reached_prologue_transfer_table_frames en ->
prologue_transfer_scopes start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
destruct prologue_move_decl as(amount & Decl).
pose proof Entry as(vs & Args & Look & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in *.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit & Optional).
assert(Witness:returning_witness_read_cell move_body move a).
{ intros u v value Visit Run.
pose proof(reached_trans _ _ _ _ _ _ Within Visit)as Actual.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(returning_prologue_witness_separate input ctxt initial k en u v value a lower
D Earlier Saved ltac:(lia) Pro Actual Above Order Run). }
intros fn u v value [->| ->] Visit Run.
- refine(initialized_scoped_get_account_keeps_high input ctxt initial k move_body move u v value a
D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)
as(key & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Tables & Phase & Addr).
exact(returning_optional_account_high move_body move entry last key result a bs pl rows n bo arr tx
log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Layout & Before & After & Buffer).
exact(returning_commit_keeps_high_cell_from_tables u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Mm Visit) Layout Before After Buffer Above Run).
Qed.
End Qz1ee8.

Module Qz1ee9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12c Qzd Qzb Qz248 Qzc4 Qz202 Qz459 Qz957 Qzb0 Qz1b4a Qz375 Qz1dd Qz30f Qz1d0 Qz7ad Qzf.

Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](Qz957.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(excluded_entry move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(Qzb.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
eval(prologue_entry en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=prologue_entry en msg).
pose proof(increment_eval s (strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(read_stored_scalar s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s (panLang.Load One(Qzb.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0) then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.

Theorem zero_transfer_excludes_move_ether {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(prologue_loads_message en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(gas_load _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=prologue_entry en msg)in *.
destruct(reach_first _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as <-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach move_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Qz1ee9.

Module Qz1eea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13c7 Qz13c6 Qz13c4 Qz13c3 Qz3ba Qz791 Qz85a Qz85b Qz79c Qz79a Qz85e Qz79d Qz7a3 Qz7a1 Qz861 Qz860 Qz85c Qz85f Qz4f8 Qz136 Qz2e6 Qz12c Qz255 Qz37d Qz257 Qz1e Qz26 Qz45f Qz1e2 Qz2ef Qz1e3 Qz15 Qz1d0 Qz1dd Qz30f Qzf Qzd.

Open Scope N_scope.







Local Example delegation_decl:
FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)).
Proof. vm_compute;reflexivity. Qed.









Import Qz866 Qz876 Qz994 Qz788 Qz875 Qz873 Qzaf Qz256 Qz483.
End Qz1eea.

Module Qz1eeb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.

Open Scope N_scope.

Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.

Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.




Definition transfer_above_cursor {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->transfer_call_frame en a.
End Qz1eeb.

Module Qz1eec.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1abb Qz1ee2 Qz12c Qz136 Qz36b Qzd9f Qz375 Qz1ee3 Qz1b4a Qz202 Qz12dc Qz788 Qz1ee4 Qz9cc Qza1.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qza0 Qz12ca Qz118d Qze0d.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz1d0.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.






Import Qz1ee8 Qz1eeb Qz1ca6 Qz782 Qz37b Qz1b41 Qz13cc Qz787.
End Qz1eec.

Module Qz1eed.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e80 Qz1e81 Qz1dcb Qz9af Qz9b0 Qz342 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz30f Qza01 Qz45f Qz26 Qzd81 Qz9b Qz1197 Qze13 Qz1518 Qz17c4 Qz1ec8 Qz310 Qz118f Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1e81 Qz1dcb Qzd02 Qzd1b Qz9af Qz9b0 Qz9f7 Qz342 Qz9fa Qz257 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qza01 Qz84f Qzd6e Qz45f Qz26 Qzd81 Qz9b Qz375 Qz1eec Qz1197 Qz1eda Qz1518 Qze13 Qza02.
Import Qz1ebf Qz1ddd Qz17be Qz163f Qz1dd7 Qz1e2 Qz85c Qz1dcc Qz1dd8 Qzf20 Qzd6c Qz89e Qz848 Qz1640 Qz1bd Qz12c Qz10bb Qzd80 Qzd78.
Definition registered_destroy_entry {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End Qz1eed.

Module Qz1eee.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd8 Qz1dd7 Qz1dcd Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz12dc Qzfe8 SiteEm Qz1029 Qz125c Qz1d0 Qz30f Qz1dd Qz15 Qz1e Qzd Qzf Qz2ef Qz1700 Qz1038.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dd9 Qz1ddc Qz163f Qz1640 Qz310 Qz248 Qz1e2 Qz10bb Qz1e3.

Import Qz1ebf Qz1eed Qz1dde Qzc4 Qz1dbf Qz1265 Qz1038 Qz1700 Qzd81 Qzd80 Qzf20 Qz1e81.
Definition destruction_mark_setter(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with
|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24)
|_=>false end
|_=>false end.
Example destruction_mark_scope:
forallb(fun p=>negb(destruction_mark_setter p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(destruction_mark_setter p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1eee.

Module Qz1eef.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e80 Qz1dcb Qzd02 Qz9af Qz9b0 Qz9f7 Qz342 Qz9fa Qz257 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz1e3 Qz30f Qza01 Qz84f Qz5d6 Qz5d4 Qz1bc1 Qz1bc2 Qzd6c Qzd6e Qz45f Qz26 Qzd81 Qz9b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz85c Qz1e81.
Example delegation_requires_initialized_tables:
before_cut tail_marker ProofBatch0086.Qz1dcb.journal_entry_mark
ProofBatch0086.Qz1dcb.before_journal_name deleg_body=false.
Proof. vm_compute;reflexivity. Qed.

Theorem delegation_storage_key input ctxt s0 k en p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->reached deleg_body en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qz1eef.

Module Qz1ef0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz10e2 Qz1038 Qz102a Qz197 Qz2ef Qzd12 Qza1 Qz505 Qz1d0 Qz1dd Qzf Qzd Qz1029 Qz125c Qz1033 Qzd13 Qz1b8 Qz1e2 Qz9a8 Qz143a Qz1e3 Qz1e Qzd5 Qz1a0 Qz8a Qzb0 Qz847.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1265 Qz1e7f Qza12 Qz9a7 Qz1dbf Qz30f Qze83 Qzf20 Qzd8d Qz1a0 Qz1700 Qzd81 Qz89e Qzd7b Qz9cd Qz2be Qzf12 Qz96 Qz819 Qzc4 Qz12c Qz1bd Qz2ef Qz848 Qzb Qz9b Qzd7f Qzdfe Qzc45 Qz1901 Qzd77 Qzd7d.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem code_mark_ready {F}(s u:state 64 F) q args buf bs tx msg fence first owns bytes b ls rt:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->
lreach getcode s q u ->calls_here q(strlit "htab_set")args ->
Qz1d0.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,set_ready(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(code_mark_prefix s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia) At Here)as(-> & K & G & D & B & Write).
destruct Here as(_ & <-).
destruct Tables as(hp & os & fs & ws & H & Al & Cap & _ & Room & _ & _ & _ & _ & Ts & _ & Tx & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & target & post & Where & (Slot & _)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base & Width & Wide & Live) & Away).
assert(SlotU:leaf_table_slot u tx 40(table_address target)).
{ destruct Slot as(Dom & Cell);split;[now rewrite D|]. unfold gas_cell;rewrite Write;[exact Cell|right;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat(strlit "t")(record_table_load(strlit "ts")40)
(proj1 Mu) Enter hs_lookup eq_refl eq_refl)as(tab & _ & Rd & Tab).
rewrite(record_table_loaded u (strlit "ts") tx 40 _ ltac:(rewrite G;exact Ts) SlotU)in Rd;injection Rd as <-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s _ hp hp _ _ _ (table_lanes target) _ Live (N.le_refl _) Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold contained_word in Cell;unfold segment_apart in Away;lia.
Qed.
End Qz1ef0.

Module Qz1ef1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e80 Qz1dcb Qzd02 Qz9af Qz9b0 Qz9f7 Qz342 Qz9fa Qz257 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz1e3 Qz30f Qza01 Qz84f Qz5d6 Qz5d4 Qz1bc1 Qz1bc2 Qzd6c Qzd6e Qz45f Qz26 Qzd81 Qz9b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz85c Qz1e81.
Import Qz1eef Qz1e85 Qz1ef0 Qz2ef Qz1700 Qzc4 Qzf20 Qz1dcc Qz1029.
Definition code_mark_registration {F}(en:state 64 F):=forall u,reached deleg_body en(function_body guestFn_get_code)u ->
exists bs tx msg fence first owns bytes,runtime_tables_owning u bs tx msg fence first owns /\
owns(block_key_address bs)bytes /\52<=bytes.

Theorem registered_code_mark input ctxt s0 k en site s key value b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->code_mark_registration en ->reached deleg_body en site s ->
calls_here site(strlit "htab_set")[gas_load(strlit "ts")40;key;value] ->
Qz1d0.entry_call s(strlit "htab_set")[gas_load(strlit "ts")40;key;value]b ls rt ->
exists hp row,set_ready(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:code_operand site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(delegated_code_site code_operand en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)
as(u & Prior & Path).
destruct(Rows u Prior)as(bs & tx & msg & fence & first & owns & len & Tables & O & Fit).
pose proof Tables as(hp & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & Bs & Ts & _).
destruct(delegation_storage_key input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk & End).
exact(code_mark_ready u s site _ (block_key_address bs) bs tx msg fence first owns len b ls rt (path_mapped _ _ _ _ Me Prior)
Tables O Fit Sk ltac:(lia) Path Here Enter).
Qed.
End Qz1ef1.

Module Qz1ef2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1eb5 Qz1e0a Qz1eb3 Qz1de7 Qz1de6 Qz1ebe Qz1de1 Qz1dc9 Qz1eee Qzc4 Qz1eed Qz1ebf Qz1e81 Qz1dda Qz1dde Qz1ddd Qz1dd9 Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1d0 Qz30f Qz1dd Qz15 Qzf20 Qzd6c Qz1e Qzd Qzf Qz1e3 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ef1.
Definition external_setter_rows {F}(en:state 64 F)(needs_row:exp 64->Prop):=
forall site s x key value b ls rt,reached deleg_body en site s ->
calls_here site(strlit "htab_set")[x;key;value] ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
Qz1d0.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->pair_setter site=false ->x<>gas_load(strlit "ts")24 ->x<>gas_load(strlit "ev")168 ->needs_row x ->setter_row_input s(set_locals ls(dec_clock s))x.

Definition authorization_source_rows {F}(en:state 64 F):=
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->registered_destroy_entry writer) /\
warm_registration en /\physical_writer_inputs en /\
(external_setter_rows en (fun _=>True) \/
code_mark_registration en /\external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40)).

Import SourceSemantics Parameters.
Import Qz7a6 Qz45f Qz26 Qz993 Qz98a Qzaf.
End Qz1ef2.

Module Qz1ef3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1eb5 Qz1e0a Qz1eb3 Qz1de7 Qz1de6 Qz1ebe Qz1de1 Qz1dc9 Qz1eee Qzc4 Qz1eed Qz1ebf Qz1e81 Qz1dda Qz1dde Qz1ddd Qz1dd9 Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1d0 Qz30f Qz1dd Qz15 Qzf20 Qzd6c Qz1e Qzd Qzf Qz1e3 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ef1.
Import Qz1e7d Qz1ef2 Qz1ddb Qz17aa Qz1a0 Qz30f Qz1029 Qz125c Qz1265 Qz1038.

Definition account_mark_registration {F}(en:state 64 F):=forall g u,In g account_mark_names ->reached deleg_body en(bodyof g)u ->
exists bs tx msg fence first owns,runtime_tables_owning u bs tx msg fence first owns.

Theorem account_entries_supply_rows {F}(en:state 64 F):
code en=guest_table ->account_mark_registration en ->external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(remaining_setter_argument en s site _ C V Here Fw S R)as(y & k & v & [= <- <- <-] & Cases).
assert(Handles:x=gas_load(strlit "bs")72 \/x=gas_load(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;
destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(account_mark_entry en s site C V Mark)as(g & Member & At).
destruct(Rows g s Member At)as(bs & tx & msg & fence & first & owns & Tables).
pose proof Tables as(hp & os & fs & ws & H & A & Cap & _).
assert(T:runtime_tables_owning (set_locals ls(dec_clock s)) bs tx msg fence first owns).
{ apply(reserved_tables_across_older_frame s (set_locals ls(dec_clock s)) bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End Qz1ef3.

Module Qz1ef4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz9b0 Qz1dc3 Qz1dc7 Qz1e7d Qz1e7a Qz85c Qz180c Qz342 Qz248 Qz1dd Qz1d0 Qzf Qzd Qz125c Qz1029.

Import Qz1e7e Qz1e0a Qz1e07.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>warm_operand a|_=>false end.
Example warm_gate_checks:
forallb(cut_entry authorization_gate warm_body_mark prefix_name)(functions guestAst)=true /\
before_cut authorization_gate warm_body_mark prefix_name deleg_body=true /\
before_cut authorization_gate warm_body_mark prefix_name(function_body guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_warm_after_gate {F}(en e:state 64 F):
code en=guest_table ->reached deleg_body en(function_body guestFn_warm_address)e ->
exists gate,lreach deleg_body en after_set_for gate /\reached after_set_for gate(function_body guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad At)as(q & gate & On & Pre & Post).
destruct reader_gate_checks as(_ & _ & _ & _ & Lex & Unique).
pose proof(marked_delegation_lexical authorization_gate en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter authorization_gate(subs deleg_body)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End Qz1ef4.

Module Qz1ef5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e7e Qz1eb7 Qz1eb4 Qz1e7c Qz1e5f Qz1ef3 Qz1ef1 Qz1dc7 Qz85c Qz1e7d Qz1e7a Qz1eb6 Qzd80 Qze0e Qzd77 Qzf20 Qz15 Qz1dd Qz1d0 Qz1029 Qz125c Qzd Qzf Qzb Qz1038 Qza01 Qz30f.
Open Scope N_scope.

Import Qz12dc Qz9b Qz2c4 Qz12c Qz1ef4 Qz1e0a Qze9e Qzf0f Qz1ddd Qz163e Qzd80 Qza12 Qzd8d Qzd7d Qzc45 Qz1bd Qzd7b Qz186a Qz819 Qz1a0 Qzc42 Qz1dac Qz1dab Qz1773 Qzd81 Qzd9f Qz848 Qz30f Qz1e3 Qz1e Qzd75.

Lemma catalog_warm_row {F}(e:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning e bs tx msg fence first owns ->message_warm_handle e child msg ->
exists hp row,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\active_child e child /\gas_cell e child 168=Word(table_address row) /\
reusable_instance_ready e hp row /\apart_from owns row.
Proof.
intros Cat(tab & Ev & Slot & Cell).
pose proof Cat as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre & item & post & Eq & ((Dom & Field) & _)).
change(gas_cell e msg 152=Word(table_address item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:runtime_catalog_slot e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(catalog_slot_row e bs tx msg fence first owns tab Cat Member)as(hp & row & H & Max & <- & Ready & Apart).
exists hp,row;auto 8.
Qed.
End Qz1ef5.

Module Qz1ef6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd5b Qz45e.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa Qz1e3 Qz1dd.
Import Qz13fc Qz14fe Qz14fd Qz1566 Qz14ff.
Import Qzd Qzd71 Qzd6c Qzdee Qz1e Qz2ef Qzf2c Qza0 Qzdf4 Qzf.

Import Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qz14d4 Qz848 Qz847 Qz89e Qzc45 Qzd7b Qz1a0 Qz3c6 Qz819 Qz1bd Qz19a Qz12c Qzb Qz9b Qz143d Qz1445 Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e Qz1210.
Import Qz176f Qz849.
Import Qzc4 Qz96 Qzc42.
Import Qz18cb Qz18e3.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz1de9 Qz1dab Qz30f Qz1029 Qz1de3 Qz989 Qz483 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz80b Qz1a79 Qz15 Qz257 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz186a Qz9a2 Qz19f Qz1d0 Qza0c Qzb0 Qz1e5d.
Import Qz1a25 Qz19cf.
Import Qz84b Qz84d Qzf0f Qzdff Qz1a23.

Import Qzd75 Qza12.
Import Qza0f Qzd81 Qzd8c.
Import Qz1e78 Qz1e77 Qz1e61 Qz1e6b Qzf20 Qzd80 Qz1e5f Qze32 Qz19cd Qz18ce Qz145a.
Import Qz1e7c Qz1ef5 Qze9e.
Open Scope N_scope.

Lemma warm_heap_unique {F}(s:state 64 F)(a b:word 64):heap_ptr_at s a ->heap_ptr_at s b ->a=b.
Proof. unfold heap_ptr_at;intros A B;rewrite A in B;injection B as E;exact E. Qed.





(* Layout and scan across one warm_address call: built at the inner setter exit z over X plus the moved row, then moved to t. *)
End Qz1ef6.

Module Qz1ef7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd5b Qz45e.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa Qz1dd.
Import Qz13fc Qz14fe Qz1566 Qz14ff.
Import Qzd80 Qzd71 Qzd6c Qzdee Qz2ef Qzf2c Qzdf4.

Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qzd81 Qzf20 Qz89e Qzc45 Qzd7b Qza0f Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e Qz1210.
Import Qz176f Qz849.
Import Qzc42.
Import Qz19cd.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz1de9 Qz1dab Qz30f Qz1029 Qz1de3 Qz989 Qz483 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz80b Qz1a79 Qz15 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz186a Qz9a2 Qz19f Qza0c.
Import Qz1e77 Qz1a25.
Import Qz84b Qz84d Qzf0f Qz1a23.

Import Qzd75 Qza12.
Import Qzf Qzd Qzb Qz99 Qz9d Qz1c6 Qzb4 Qz129.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qzd5 Qz13b Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1d0 Qz822 Qza0.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz1439 Qz1e3.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8 Qza1.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz1e78 Qz14fd Qz1e5d Qz145a Qzdff.
Open Scope N_scope.

(* The temporary band region over X: X pieces above lo below the old heap pointer, and single words inside X pieces. *)
Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=
lo<=w2n b /\w2n b+n<=w2n hp /\(X b n \/(n=8 /\exists p k,X p k /\contained_word p k b)).

Lemma band_region_wide X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_ & _ & [Xb|(-> & _)])W;[exact Xb|lia]. Qed.

(* Directory pieces are at least 24 bytes: a band read cover projects back to X. *)
Lemma read_covered_scan_project {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(band_region_wide X lo hp b len(DirCover b len P)).
exact(proj1(proj2(directory_piece_bounds t h0 dir parts records zones Dir b len P))).
Qed.

(* A lookup cell covered by a band word lies in the X piece containing that word. *)
Lemma covers_lookup_project {F}(t:state 64 F)bs tx msg owns X lo hp:
covers_runtime_lookup t bs tx msg owns(band_region X lo hp) ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b & len & (_ & _ & [Xb|(-> & p & k & Xp & Cp)]) & Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold contained_word in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.

(* Index segments are at least 24 bytes: a band index cover projects back to X. *)
Lemma index_cover_project {F}(t:state 64 F)top X lo hp:
named_builder_index_covered t top(band_region X lo hp) ->named_builder_index_covered t top X.
Proof.
intros C ix N R b len S;apply(band_region_wide X lo hp b len(C ix N R b len S)).
destruct(fresh_instance_is_reusable t top ix R)as(Bi & Wi & Si & Ri).
exact(proj1(proj2(reusable_table_contents_segments t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End Qz1ef7.

Module Qz1ef8.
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
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a11 Qz1a0f Qz19cd Qz19f9 Qz1666 Qz1665 Qz1661 Qz1509.
Import Qz1a12.
Import Qz769 Qz166c Qz13fc Qz13fa Qz81c.
Lemma reusable_segment_above_address {F}(s:state 64 F)hp r b n:
reusable_instance_ready s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & z & live & slots & Lay & _) Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem code_lookup_preserves_slab_storage_index {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
(forall b n,instance_segments ix b n ->w2n dir<=w2n b /\ w2n b+n<=w2n buf) ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->
w2n buf<=w2n(load_table(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address ix)) /\ instance_ready t top ix /\
forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros owns M Sk (Runtime & h & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Rest) P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
set(spec:=Build_record_table 40 52 56 8).
destruct(row_binding_member s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart(block_key_address bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply Qze0e.active_key_region) S);unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx _ q rv M P A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as((top & Hp & Al & Grow) & _ & Keep).
assert(Addr:load_table(memory s)tx 40=table_address q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(table_address q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b n S)as(Lo & Size & End).
destruct(Span b n S)as(Left & Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(reusable_segment_above_address s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(body,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- destruct Ready as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes ix)_ Live (proj1 Grow) Width eq_refl (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Words).
Qed.
End Qz1ef8.

Module Qz1ef9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd5b Qz45e.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa Qz1dd.
Import Qz13fc Qz14fe Qz1566.
Import Qzd80 Qzd71 Qzd6c Qzdee Qz2ef Qzf2c Qzdf4.

Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qzd81 Qzf20 Qz89e Qzc45 Qzd7b Qza0f Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e Qz1210.
Import Qz176f Qz849.
Import Qzc42.
Import Qz19cd.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz1de9 Qz1dab Qz30f Qz1029 Qz1de3 Qz989 Qz483 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz80b Qz1a79 Qz15 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz186a Qz9a2 Qz19f Qza0c.
Import Qz1e77 Qz1a25.
Import Qz84b Qz84d Qz1a23.

Import Qzd75 Qza12.
Import Qzf Qzd Qzb Qz99 Qz9d Qz1c6 Qzb4 Qz129.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qzd5 Qz13b Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1d0 Qz822 Qza0.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz1439 Qz1e3.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8 Qza1.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a Qzdff.
Import Qz1ef7 Qz1e78 Qz1ef6 Qz14ff Qz1ef8 Qzf0f.
Open Scope N_scope.

(* registered_scan_index_owned_frame for a write band: only cells in [lo, old hp) need to be kept, given that every lookup cell,
   directory read piece and builder-index segment lies above lo. *)
Theorem registered_scan_band_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
index_message_separation s msg ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->named_builder_index_covered s hp X ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->
lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\index_message_separation t msg /\
covers_runtime_lookup t bs tx msg owns X /\named_builder_index_covered t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->lo<=w2n b).
{ pose proof RC as(_ & h0 & parts & records & zones & old & fresh & index & H0 & _ & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Ready)(fresh_instance_is_reusable s hp ix R)Ea)as Ei;subst ix.
pose proof(reusable_segment_above_address s hp index b len(fresh_instance_is_reusable s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & Bl & Tl & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(catalog_read_piece_floor s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len P))). }
assert(CovY:covers_runtime_lookup s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(warm_heap_unique s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b & len & Xb & Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La & Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold contained_word;lia. }
assert(IxY:named_builder_index_covered s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(fresh_instance_is_reusable s hp ix R)as(Bi & Wi & Si & Ri).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a(Lb & Hb & _)Ca;unfold contained_word in Ca;apply Band;lia. }
destruct(registered_scan_index_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y
M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt & Ixt & Covt & IxCt).
split;[exact(read_covered_scan_project t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(covers_lookup_project t bs tx msg owns X lo hp Covt).
- exact(index_cover_project t top X lo hp IxCt).
Qed.
End Qz1ef9.

Module Qz1efa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qz150d Qzd5b Qz45e.
Import Qzd7f Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa Qz1dd.
Import Qz13fc Qz14fe Qz1566.
Import Qzd71 Qzd6c Qzdee Qz2ef Qzf2c Qzdf4.

Import Qz1565.
Import Qz156a Qz176d.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qza0f Qz19a Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qzd78 Qz197e.
Import Qz176f Qz849.
Import Qzc42.
Import Qz19cd.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz1de9 Qz1dab Qz30f Qz1029 Qz1de3 Qz989 Qz483 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz80b Qz1a79 Qz15 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz186a Qz9a2 Qz19f.
Import Qz1e77 Qz1a25.
Import Qzf0f Qz1a23.


Import Qzf Qzd Qzb Qz99 Qz9d Qz1c6 Qzb4 Qz129.
Import Qz970 Qza2d Qzb0 Qz1e Qz13b Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1d0 Qz822 Qza0.
Import Qz7da Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz1439 Qz1e3.
Import Qz143d Qz1436 Qz1431.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445.
Import Qz1447 Qz14d3.

Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz14e7.
Import Qz14fa Qz14fb Qz1b8 Qza1.
Import Qz14fc Qz14d4 Qz14eb Qz1446.
Import Qz197f Qz19cf Qz18cb Qz18e3.
Import Qz14fd Qz1e5d Qz145a.
Import Qz1ef7 Qz1e78 Qz14ff.
Import Qze0e Qza01 Qzd5 Qza07.
Import Qzd80 Qz84d Qz84b Qzc45 Qz819 Qza12 Qzd81 Qz848 Qz1a0 Qza0c Qzd75 Qzd7b Qz89e Qz9b.
Import Qz1ef9 Qz192c Qz1210 Qzdff Qz1ef6 Qzf20.
Open Scope N_scope.

(* Every lookup cell lies in [bs, hp): the records by the table layout, row segments by apartness from the owned withdrawal prefix. *)
Lemma lookup_cells_above_block {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h & os & fs & ws & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & _).
pose proof(warm_heap_unique s h hp Ptr H)as E;subst h.
unfold lookup_layout_cell in At;destruct At as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1 G r I)as(R & Ap).
pose proof(table_segment_above_prefix s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi & Wi & Si & Ri).
destruct(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len Seg)as(_ & _ & Hb).
lia.
Qed.
End Qz1efa.

Module Qz1efb.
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
Import Qzd Qzf Qz1e3 Qz1d0 Qz49d Qz95.
Import Qz49e Qz49f Qz4a0.
Import Qz16b7.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz30f Qzdeb Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz95.

Import Qz429 Qz424 Qz422.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705.
Import Qz171b Qz1716 Qz170c Qz956 Qz348 Qz1709 Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz163d Qz1633 Qz1631 Qz1638 Qz1636.
Import Qz1707.


Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz15cf Qz161b Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qze6d.
Import Qz1734.
Import Qz172f Qz162e.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1735.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze00.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.

Import Qzdfe.

Import Qz1607 Qzf1f Qz769 Qz136.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd5b Qz45e.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qz150a Qz1459 Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qz1e3 Qz1dd Qz1bd Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qz14d4 Qz1566 Qz14ff.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.
Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz1773 Qz1770 Qz176f Qz1210 Qzd8d.
Import Qzd7d.
Import Qz197e.

Import Qz19cf Qz19cd.
Import Qz192f Qz49f Qz49e Qz483.
Open Scope N_scope.

Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(function_body guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma warm_avoids_error {F}:@avoids_evm_error F(function_body guestFn_warm_address).
Proof. exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 11)_ warm_cannot_raise_evm). Qed.
(* A finished warm_address call returns normally. *)
Lemma warm_finish_returns {F}(s t:state 64 F)o:code s=guest_table ->
evaluate(function_body guestFn_warm_address,s)=(o,t) ->finish_or_error o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with
|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity
|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(warm_avoids_error s t x C E)
end.
Qed.
End Qz1efb.

Module Qz1efc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd5b Qz45e.
Import Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qz14f9 Qzd74 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa Qz1e3 Qz1dd.
Import Qz13fc Qz14fe Qz14fd Qz1566 Qz14ff.
Import Qzd71 Qzd6c Qzdee Qz2ef Qzf2c Qza0 Qzdf4.

Import Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qz14d4 Qz848 Qz847 Qz89e Qzc45 Qz1a0 Qz3c6 Qz1bd Qz19a Qz9b Qz143d Qz1445 Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qz197e Qz1210.
Import Qz176f Qz849.
Import Qzc42.
Import Qz18cb Qz18e3.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz1de9 Qz1dab Qz1029 Qz1de3 Qz989 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz1a79 Qz15 Qz257 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz186a Qz9a2 Qz19f Qz1d0 Qz1e5d.
Import Qz1a25 Qz19cf.
Import Qz84d Qzf0f Qzdff Qz1a23.

Import Qzd75 Qza12.
Import Qza0f Qzd8c.
Import Qz1e78 Qz1e61 Qzf20 Qz1e5f Qze32 Qz19cd Qz18ce Qz145a.

Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.
Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Import Qz12a.

Import Qz12b.
Import Qz12c Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import Qz78 Qz79.
Import Qz1efb Qz1e6b Qz1e62 Qz96 Qz1e7c Qz1ef5 Qze9e Qz483.
Import Qzea5 Qzd80.
Import Qza0c Qz80c Qza11 Qz80b.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qz9f8 Qz9cc Qzd2d.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qzf11 Qz136.
Import Qz1ef6 Qz1e77 Qzd81 Qzf1f Qz1ae9 Qz769.
Open Scope N_scope.

Lemma warm_msg_first_row_bytes {F}(s:state 64 F)(msg:word 64) wl:
List.Forall2(represents_block_row s msg)Qzd80.message_access_rows wl ->
exists w1,List.In w1 wl /\gas_cell s msg 152=Word(table_address w1) /\table_bytes w1=20.
Proof.
intros W;unfold Qzd80.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.

(* The warm slot child+168 holds a word: warm_address loads it as htab_set's table argument. *)
Lemma warm_slot_word {F}(s t:state 64 F)(child:word 64)ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,gas_cell s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & _ & Etab & _).
exists tab;exact(load_glob_w s _ child 168 tab Ev Etab).
Qed.

(* The actual warm row at a warm_address call inside the preparation links. *)
Lemma warm_row_at_call {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->
exists r,gas_cell s msg 152=Word(table_address r) /\gas_cell s child 168=Word(table_address r) /\table_bytes r<=24 /\
forall hp,heap_ptr_at s hp ->truncate_row s hp r.
Proof.
intros M Ev Run(RM & (L168 & _) & W152 & _).
destruct(warm_slot_word s t child ret M Ev Run)as(tab & Wt).
destruct W152 as(h1 & r & G152 & Tr1).
assert(Et:tab=table_address r).
{ unfold load_table in L168;unfold gas_cell in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0 & old & fresh & warm & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & G & _ & _).
destruct(warm_msg_first_row_bytes s msg warm Wl)as(w1 & Iw & Ew1 & Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:table_address w1=table_address r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(reusable_address_unique s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(warm_heap_unique s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End Qz1efc.

Module Qz1efd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dac Qz17de Qzd75 Qza12 Qzc42 Qza0c Qz819 Qz186a Qzb Qz2c1 Qz9b Qz1a0 Qz1dab Qz12c Qz1e Qz1d0 Qz1791 Qze32 Qz847 Qz483 Qze93 Qz87b Qz248 Qzf Qzd.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qzf Qzd Qz1a0 Qz9b Qz1e Qza1 Qza0 Qz1d0 Qz1791 Qz17dd Qzf12 Qze32 Qza12 Qz819 Qz1265 Qz2c1 Qzfc9 Qz12c Qzb Qz96 Qz17d9.
Import Qz1607 Qze6d Qze6a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import words.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qz136.
Import Qz1ae8 Qzf0f Qzf1f Qzf33 Qzf57.
Import Qz1e08 Qz17de Qz1ae9.
Import asm.
Import Qz1257 Qz165e Qz5d7 Qz463 Qz248 Qz633 Qzc8c Qz432 Qz168e Qz348 Qz255.
Import list.
Import alist.
Import Base.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136.
Import Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0 Qze04 Qzd80.
Import Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz1a0 Qz9b Qz1e3 Qze74 Qzee7 Qz2e8 Qz2d0.
Import Qz361 Qz6f Qzeb Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz487 Qza1 Qzef3 Qzef4 Qzef0 Qzef2 Qz505 Qzf0a Qzf09 PlacedSites.
Import Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3.
Import Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9.
Import Qzfd5 Qzfb3 Qzfe8 Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz957 Qzfef.
Import Qz958 HandlerFam3 Qzff0 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956 CoreSites3.
Import Qz1026 Qz1e4 Qzd5 Qz1ff Qz1027 Qzaf Qzb0 Qz2e9 Qz1028 Qz953 Qz509 Qz1029.
Import Qzfcf Qzfce Qz15e Qzfbd Qz1e6 Qzfb1 Qz135 Qzfb0 Qz102a Qz1032 Qz1033 Qz1034.
Import Qz1036 Qz426 Qz424 Qz422 Qz11 Qzfd8 Qz1031 Qz99 Qz2c1 Qz1038 Qz8ee Qz1252.
Import Qz1253 Qz1254 Qz1255 Qz1256 Qz1053 Qz7b0 Qz14c9 Qz5d4 Qz5d5 Qz306 Qz15 Qz5d6.
Import Qz30a Qz5d8 Qz168a Qz1684 Qz1685 Qz1688 Qze8a Qz350 Qz1022 Qz168b Qz852.
Import Qz98a Qz862 Qz987 Qz988 Qz640 Qz163 Qzff3 Qz2be Qz9f1 Qzff4.
Import Qzd23 Qzff6 Qzff7 Qz98c Qz85d Qz197 Qz9f3 Qzd24 Qz7b5 Qz45e.
Import Qz342 Qz26 Qz30c Qz310 Qz9af Qz993 Qz459 Qz46a Qz858 Qz377 Qz428 Qz7f3.
Import Qz7f2 Qz7b2 Qz7a8 Qz34b Qz5ec Qz7b3 Qz7cf Qz345 Qz9f8 Qzd28 Qz7b4.
Import Qzff9 Qz7ca Qz5d1 Qz795 Qz7d9 Qz7ce Qz9c8 Qz7d0 Qz339 Qz7ad.
Import Qz7d1 Qz7f7 Qz3d4 Qz34e Qz341 Qzd81 Qz7d6 Qz969 Qz850 Qz7ae Qz7d2 Qz7f0.
Import Qz1009 Qz1008 Qz100a Qz1de Qzc7 Qz5cb Qz647 Qzd25 Qzaff Qzff5.
Import Qz1007 Qzffa Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz1d7 Qz98 Qz8e Qz18e Qz3eb.
Import Qz1d8 Qz2d4 Qz4f8 Qz789 Qz2e6 Qz37d Qz954 Qz9c5 Qzef5 Qz955 Qzefb.
Import Qzefc Qz869 Qz466 Qz259 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d.
Import Qz327 Qzfb9 Qzfe9 Qz100b Qz1011 Qz1012 LowCells Qz1013 Qz1014 Qz1017 Qz1018 Qzddd.
Import Qz769 Qz1019 Qz101a Qz101b Qz4b2 Qz101c Qz1020 Qz45f Qz4b6.
Import Qz4b5 Qz168c Qz168d Qz101d Qz101f Qzd9b Qz4b1 Qz101e Qz1689 Qz1687 Qz9ab.
Import Qzcef Qzd78 Qzd7f Qzd79 Qzd77 Qza01 Qz1518 Qz822 Qzc41 Qz157f Qza14 Qza27.
Import Qz157e Qz1150 Qz9cc Qz1537 Qz1509 Qz14eb Qzd02 Qz9b0 Qz84f Qzd04 Qz1493 Qzd6b.
Import Qz157d Qz156d Qzafe Qz1487 Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qz1532.
Import Qz1508 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz1485 Qz155a Qze78 Qzd7b Qz819 Qzd97 Qz89e.
Import Qz84d Qz848 Qzc45 Qzebc Qzf46 Qz1576 Qza12 Qz1bd Qz80b Qz15b1 Qza2a Qzb48.
Import Qzb49 Qzb33 Qz1d1 Qz7b1 Qz9b1 Qz50f Qz9c9 Qz9d4 Qz9dd Qz351 Qz1db Qz462.
Import Qz9e1 Qz847 Qz849 Qz9ca Qz9d8 Qz81f Qz9d9 Qz9fb Qz9fa Qza02 Qz9f9.
Import Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4 Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e Qzb4a Qzb2f Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4.
Import Qz6a7 Qzbe6 Qzbe9 Qzc82 Qzc8b Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81 Qzcb9 Qzcbf.
Import Qzcbd Qzcc0 Qz7a5 Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qzce5.
Import Qz208 Qzce8 Qzce7 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d Qzd5f.
Import Qzd5d Qzd5b Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qzc44 Qzd73 Qzd74 Qzd69.
Import Qzd6c Qzc42 Qzd75 Qz5bd Qza0c Qz80c Qza11 Qzd7a Qzd8a Qz84b Qzdfb Qz465.
Import Qz309 Qz1ee Qzd22 Qzd2e Qzd2d Qzdfc Qzeba Qz8a6 Qzebb Qzb1 Qz15b2 Qz1580.
Import Qz15b3 Qze76.
Import Qz169f.
Import panProps.
Import finite_map alist.
Import Qz100d Qz1692 Qz1695 Qz1694 Qz16a0 Qz16a1.
Import Qz16a2 Qz1696 Qz1258 Qz16a4 Qz16a7 Qz16a5 Qz16a8.
Import Qzcac Qz16ab Qz1697 Qz1698 Qz1699 Qz169a.
Import Qzf02 Qz1690 Qz168f Qz1691 Qz4ae Qz169b Qzc1 Qzed Qzecf Qz7cd Qz1693.
Import Qz381 Qzff Qz9a Qz382 Qz383 Qz8a Qz100 Qz159 Qzf2 Qz384 Qz385.
Import Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6 Qz343 Qz250 Qz137.
Import Qz3de Qz3ab Qz3b2 Qz9d Qzb2 Qzc Qz3df Qz9c Qz3e0 Qz3e1.
Import Qz22 Qz76 Qz2c0 Qz3e3 Qz3d6 Qz32d Qz112 Qz3e4 Qzf0 Qz3e5 Qz3e7.
Import Qz3e6 Qz3e8 Qz3e9 Qz3ea Qz3ec Qz3ed Qz3ee Qz3ef Qz3f0 Qz3aa Qz3f1 Qz3f4.
Import Qzcb Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f Qz45d Qz45c Qz45a Qz307 Qz308 Qz336 Qz317 Qz313.
Import Qz25e Qz46b Qz46f Qz464 Qz207 Qz7cc Qz7aa Qz773 Qz747 Qz470.
Import Qzf06 Qz491 Qz37f Qz100c Qze07 Qz100f Qz1010 Qz169c Qz169d Qz9e8 Qz1021 Qz169e.
Import Qz476 Qz312 Qz33e Qz33f Qz340 Qz2e4 Qz1d5 Qz34d Qz34f Qz352 Qz353.
Import Qzd7 Qz355 Qz4b0 Qz2e2 Qz1d9 Qzc0 Qz3c4 Qz3d0 Qz3cf Qz4b7 Qz4b8 Qz9cf.
Import Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz9d6 Qz5e2 Qz305 Qz7f8 Qz311 Qzd9c Qzde4.
Import Qz16ac Qz16b2.
Import Qz16a6 Qzb45 Qzb42 Qz16a9 Qz16aa Qz16af Qz16b1 Qz16b0 Qze Qz16ae Qz1259.
Import Qz7a6 Qz20e Qz12 Qz3d7 Qz429.
Import Qz16b4 Qz16b3.
Import Parameters SourceSemantics.
Import option.
Import Qz13bb Qz125a Qz125b Qz125c Qzcc9 Qzcc7 Qz2ed Qzcca Qzcc5 Qzcc6 Qz1e0 Qz1df.
Import Qz209 Qz3da Qz90 Qz8f Qzcc2 Qza2 Qz17 Qzcc8 Qza Qz77 Qzfb Qzf7.
Import Qz2ee Qz4c4 Qzcc3 Qzcc4 Qz78 Qz79.
Import Qz130d Qza35 Qza36 Qz9e1 Qz7a5 Qz1259 Qz9af Qz7a6 Qz16b3 Qz16b5.
Import Qz8a5 Qz19b Qz7d8 Qz7da Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz19f.
Import Qz1c0 Qz1b6 Qz7f1 Qz51e Qz5da Qz5bf Qz55b Qz7f4 Qz7f5 Qz5c9 Qz7f6 Qz525.
Import Qz5c7 Qz7fc Qz7fb Qz7fd Qz802 Qz803 Qz81b Qz818 Qz81c.
Import Qz19a Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz83a Qz838 Qz82c Qz834 Qz83b Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz845 Qz84a Qz84c Qz9de Qz9df Qz9e0 Qz9c7 Qz9e2 Qza34.
Import Qz16b6 Qz16b8 Qzcbd.
Import Qzcbc Qzcff Qzcfe Qz16b7.
Import Qz16c3 Qz16c2.
Import Qz16c1 Qz30b Qz30d Qz30e Qz95 Qz16bf LinRel Qz16be Qz16b9 Qz16ba Qz16bb LinDom.
Import Qz3b1 Qz123 Qz16c0.
Import Qz16c4 Qz16c8 Qz16db Qz16da Qz16af.
Import ZArith.
Import Qz1264 Qz13ba Qz16c5 Qz16c6 Qz16c7 Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz16ce.
Import Qz95a Qz502 Qz7a0 Qz98b Qz16d6 Qz16d5 RmdEffect ShaEffect.
Import Qz16dc.
Import Qz16f0 Qzce0 Qz16b3 Qz16b6 Qz16b8 Qzcbd Qz1697.
Import Qz427 Qz16dd Qz16e0 Qzbfc Qzcba Qz16e2 Qz5ef Qz16e4 Qz102e Qz16e5 Qzff8.
Import Qz10d5 Qz16e6 Qz16e7 Qz16ea Qzccc Qzce1 Qz16eb Qz16ec Qzcdf Qz16ed Qz16ee.
Import Qz16ef Qzccb Qz13c1 Qz13be Qz13bf Qz13c0 Qz13bd Qzcd3 Qz16f1.
Import Qz16f2 Qz16f3 Qz16f4 Qz16f5 Qz16f6 Qz16f7 Qz16f8 Qz16fa Qz16fb Qz16fc.
Import Qz125a Qz1257 Qz1255 Qz1034 Qz953 Qz1029 Qz1038 Qz1011.
Import Qz1c0 Qz1be Qza0d Qz19c Qz1bb Qz1b6 Qz1a0 Qz1bd Qz1b9 Qz1ae Qz195 Qz19a Qz12c.
Import Qz7b2 Qz7a8 Qz258 Qz248 Qz256 Qz957.
Import Classical.

Import Qz1d0 Qz30f Qzb Qzdeb Qz9b Qzb0 Qz11 Qzfe Qz1b8 Qz1d6 Qz169d Qz102a Qz16f2 Qz1038 Qz953 Qz95.

Import Qz428 Qz429 Qz424 Qz422 Qz45e.
Import Qz1e8 Qz1e6 Qz1032 Qz1031 Qzc4 Qz1e4 Qz505.
Import Qz1706 Qz1705 Qz84d.
Import Qz171b Qz1716 Qz170c Qz956 Qz248 Qz348 Qz1709 Qzf Qze13 Qz84f.
Import Qz171c Qz1724 Qzf32 Qz1725 Qz1726 Qz170a Qzc7 Qzf11 Qzf95 Qzf26 Qzd5 Qz1701 Qzf2b.
Import Qz1727 Qz170f Qz170e Qz170d Qz16fb Qz125c Qz1700 Qzd77 Qze02.
Import Qz1728 Qz160a Qz1609 Qz1029 Qz8a Qz163d Qz5cd Qz1633 Qz1631 Qz1638 Qz2ef Qz1636.
Import Qz1707 Qza0.
Import Qzd79 Qzd78.
Import Qzf20 Qzf0f.
Import Qz172b.
Import Qz15ea Qz822 Qz846.
Import Qzdf4 Qz1612 Qz1613 Qz161c Qzd6e Qz9af Qz257 Qz15cf Qz161b Qz15da Qz1e Qz2c1 Qz15f2.
Import Qz172e.
Import Qzf8d Qzf8f Qz123c Qzf8b.
Import Qz1730 Qz162f.
Import Qz1732.
Import Qzc45 Qze6d.
Import Qz1734.
Import Qz172f Qz1615 Qz162e Qze35.


Import Qz1738 Qz1736.

Import Qz173a Qz1733 Qz1634.
Import Qz162c Qz163a.
Import Qz173e Qz173f.
Import Qz1731 Qz1735 Qz817.
Import Qz1741 Qzdee Qz1666.
Import Qz1742 Qz1744 Qz142d Qzdec Qza1.
Import Qz1737 Qze03 Qze2a Qze00 Qz3c6.
Import Qz1745 Qz1740 Qz173c Qz173b Qz15fd.
Import Qz849 Qz848 Qz81f Qz89e Qz84a.
Import Qz1747 Qz172d Qz172a.
Import Qz1746 Qz1657 Qz1639 Qz1650 Qz1748 Qz169b Qz1708 Qz1729.
Import Qz1739 Qz172c.
Import Qz174a Qz1794 Qz1793 Qza12 Qz1a0 Qz1210 Qz162b Qz1629 Qz170b Qz281 Qzd6c.

Import Qzd8c.
Import Qz819 Qzd81 Qza0f Qzd8d.
Import Qzdfe.
Import Qzdff Qzd7b Qz1bd Qzd7d Qzd80 Qz12c Qz96.
Import Qz1ae9 Qze6a Qze32 Qz1607 Qzf1f Qz769 Qz136.
Import ffi.
Import Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qz5cd Qz428 Qz1d1 Qzb0 Qz12a5 Qz7b4 Qz8a Qz5ce Qz157b Qz22 Qzb1 Qz847 Qz818 Qz1db Qzc0 Qz7d2 Qz1e2 Qz1755 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce.
Import Qz186a Qzc7 Qz81e Qz19f Qz1450 Qz1ae9.
Import Qz1e61 Qz1795 Qz1e62 Qz1e63 Qz1210 Qze6a.
Import Qz17de Qze66.
Import Qzd77.
Import Qz144a Qzc42 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz957 Qz9a7.
Import Qz1532 Qz1508 Qz1457 Qz13fc.
Import Qz15dc Qz15dd Qz1564.

Import Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Import Qz15d4 Qzd7a Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1dd Qz2ef.
Import Qz15d6 Qz15d9.
Import Qz15d7 Qz143c.
Import Qz1938.
Import Qza12 Qzd8d Qza0c Qz1502 Qza11 Qzdff Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Import Qz1615 Qze35 Qzf12 Qz1605 Qz1731 Qz81a Qz81b Qz5bd Qza0f Qzf8b.
Import Qz18b4.
Import Qz1939.

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qz145a Qzd7d.
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Import Qz18c3 Qz1569.
Import Qz1e68 Qz193a Qze32 Qz817 Qze2a.
Import Qz1e69 Qz1e6a.
Import Qz19cf Qz19cd Qz1565.
Import Qz1e6b Qz1e6c Qz17dd Qzf0f.
Import Qz18ce Qz1e76.
Import pan_commonProps.
Import Qza01 Qz150d Qzd5b Qz45e.
Import Qzd77 Qz1508 Qz1532 Qz150a Qz1459 Qz14f9 Qzd74 Qz1448 Qz1457 Qzcef.
Import Qz1568.
Import Qze00 Qze01 Qze03 Qz14aa Qz1e3 Qz1dd.
Import Qz13fc Qz14fe Qz14fd Qz1566 Qz14ff.
Import Qzd71 Qzd6c Qzdee Qz2ef Qzf2c Qza0 Qzdf4.

Import Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qzd8d.
Import Qzd7d.



Import Qz1569.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19f9 Qz14d4 Qz848 Qz847 Qz89e Qzc45 Qz1a0 Qz3c6 Qz1bd Qz19a Qz9b Qz143d Qz1445 Qz19e7.
Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qz197e Qz1210.
Import Qz176f Qz849.
Import Qzc42.
Import Qz18cb Qz18e3.
Import Qz1dec Qz1dea Qz1e5e Qz1daa Qz1e01 Qz1deb Qz1dac Qz1de9 Qz1dab Qz1029 Qz1de3 Qz989 Qz258 Qz5c2 Qz5c0 Qz1c Qz256 Qz1a79 Qz15 Qz257 ProtectedGlobal Qz348 Qz1e2 Qz7f2 Qz186a Qz9a2 Qz19f Qz1d0 Qz1e5d.
Import Qz1a25 Qz19cf.
Import Qz84d Qzf0f Qzdff Qz1a23.

Import Qzd75 Qza12.
Import Qza0f Qzd8c.
Import Qz1e78 Qz1e61 Qzf20 Qz1e5f Qze32 Qz19cd Qz18ce Qz145a.

Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.
Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Import Qz12a.

Import Qz12b.
Import Qz12c Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import Qz78 Qz79.
Import Qz1e6b Qz1e62 Qz96 Qz1e7c Qz1ef5 Qze9e Qz483.
Import Qzea5 Qzd80.
Import Qza0c Qz80c Qza11 Qz80b.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qz9f8 Qz9cc Qzd2d.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qzf11 Qz136.
Import Qz1ef6 Qz1e77 Qzd81 Qzf1f Qz1ae9 Qz769.
Import Qz1efc Qz1efb.
Open Scope N_scope.

(* The key argument of warm_address is a word local. *)
Lemma warm_key_word {F}(s t:state 64 F)ret:
mapped s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,has_word s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & _).
exists kw;cbn[eval lookup_kvar]in Ek;unfold has_word;exact Ek.
Qed.

(* joint_warm_case with the warm row and slot produced from prep_links and the call itself. *)
End Qz1efd.

Module Qz1efe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1da9 Qz1dc1 Qz1dc2 Qz1da8 Qz85c Qz847 Qz1dc3 Qz1dc4 Qz1dab Qz505 Qz1a0 Qz9b Qz1700 Qz1038 Qz15 Qz1e3 Qz1dd Qz1d0 Qz30f Qz1029 Qz1c9f Qz102a Qzb Qz248 Qz459 Qz125c Qz1c9c Qz1c9b Qz180c Qz1e Qzf Qzd Qz2ef Qz45f Qz26.
Import extra.
Import Qzc7 Qz1dc5 Qz1dc8 Qz1dac Qz1dc7.
Import Qz953 Qz1dc9 Qz1dde Qz186a Qzc42 Qza12 Qz819 Qz81e Qza0c.
Import Qz1de0 Qz1de1 Qz1de2 Qz1de4 Qz1de5 Qza2 Qz78f Qz785 Qz1248 Qza1 Qza0 Qz487 Qze0d Qz2e9.
Import Qz256 Qz1de6 Qz85b Qz79d Qz85e Qz257 Qz37d Qz5bd Qz96 Qz2da Qz79b Qz1974.
Import Qz1de7 Qz17de Qze32 Qz1791 Qz12c Qzd75.
Import Qz1de8 Qz1e02 Qz1e03 Qz1e04 Qz1e0a.
Import Qz7a5 Qz1e29 Qz1e2c Qz1e0c Qz1e20 Qz1e21 Qz1e22 Qz1e23 Qz1e25 Qz483 Qz1192 Qz45e Qz45d Qz633 Qz5d7 Qz5ef Qz5d4 Qz5d8 Qz432 Qzefb Qz1cae.
Import Qz1e27.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Import Qz110d Qz351 Qz16e9.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz342 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1827 Qz1031.
Import Qz1828 Qz1829.
Import Qz1822 Qz1823.
Import Qz1e2a Qz1e2b Qz182a Qz16ee Qz16e7 Qz1825 Qz7a5 Qz7a6 Qz7b2 Qz16de Qz427 Qzefb Qz1265 Qz192f Qz4a1 Qz49f.
Import Qz1192 Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1e3 Qz9b Qz255 Qz2ef Qz16fb Qz1c9f Qz79f Qz1029 Qz1697 Qz1e2 Qz1ca8 Qz1ca5 Qz1ca9 Qz1a0 Qz96 Qz125c Qzb Qz12c.
Import Qz1c9c Qz1c9b Qzfc9 Qz102a Qz3de Qz16c8 Qz1e Qz169d Qz136 Qz16f8 Qz16a3 Qz1cac Qz1c95 Qz8e Qz9d Qz306 Qz13ba Qz1038 Qzb0.
Import Qz7d2 Qz953 Qz5d4 Qz7b4 Qz5d5 Qz5d6 Qz432 Qz1283 Qz248 Qz459 Qz1cae.
Import Qz45c Qz5ef Qz15 Qz462 Qz45e Qz26 Qz45d Qz428 Qz5d7 Qz633.
Import Qz785 Qz1248 Qz1974 Qza1 Qz483 Qz487 Qz1e1e Qz1e1f Qz1e0b Qz1e0c Qz954 Qz256.
Import Qz1e2d Qz1e2c Qz1e20 Qz1e21.
Open Scope N_scope.

(* One older cell kept across recovery_body, for any floor above the sponge frontier and the workspace. *)
Theorem recovery_cell_frame {F}(start en:state 64 F) cell ws:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->w2n ws+640<=w2n cell ->
(forall p z,reached recovery_body en p z ->FLOOKUP(globals z)workspace_key=Some(ValWord ws)) ->
forall out t,evaluate(recovery_body,en)=(out,t) ->launch_flow out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(path_code _ _(proj1 M)_ _ Full)as C.
eapply(recovery_older_cells start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+ exact(recovery_header_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+ destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
* exact(recovery_bytes_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
* destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(recovery_nonce_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++ exact(recovery_scalar_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++ assert(Id:f=strlit "secp256k1_recover").
{ unfold recovery_pending in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(recovery_curve_older_word start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End Qz1efe.

Module Qz1eff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzd81 Qzd80 Qzf1f Qz769 Qz819 Qzf20 Qza12 Qz89e Qz848 Qz12c Qza0c Qzdff Qzd79 Qzd78 Qzd7d.
Open Scope N_scope.
Theorem linked_warm_tables_above_block {F}(s:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning s bs tx msg fence first owns ->owns (n2w 88)(w2n bs+80-88) ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds) Low (Ac & St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with reusable_instance_group _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(table_address r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base & _) & Apart).
specialize(Apart _ _ _ _ Low (or_introl(conj eq_refl eq_refl))).
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off [->| ->];[rewrite Ac|rewrite St];unfold load_table;unfold gas_cell in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];
apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary runtime_warm_tables_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros Tables Links;apply(linked_warm_tables_above_block s bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End Qz1eff.
