From Candidate Require Import ProofBatch0095 ProofBatch0084 ProofBatch0092 ProofBatch0000 ProofBatch0058 ProofBatch0018 ProofBatch0009 ProofBatch0036 ProofBatch0046 ProofBatch0023 ProofBatch0024 ProofBatch0014 ProofBatch0022 ProofBatch0004 ProofBatch0037 ProofBatch0094 ProofBatch0097 ProofBatch0089 ProofBatch0053 ProofBatch0034 ProofBatch0001 ProofBatch0062 ProofBatch0055 ProofBatch0042 ProofBatch0047 ProofBatch0005 ProofBatch0015 ProofBatch0086 ProofBatch0061 ProofBatch0080 ProofBatch0056 ProofBatch0054 ProofBatch0076 ProofBatch0045 ProofBatch0093 ProofBatch0069 ProofBatch0065 ProofBatch0057 ProofBatch0043 ProofBatch0013 ProofBatch0079 ProofBatch0044 ProofBatch0051 ProofBatch0088 ProofBatch0083 ProofBatch0019 ProofBatch0012 ProofBatch0085 ProofBatch0075 ProofBatch0039 ProofBatch0027 ProofBatch0016 ProofBatch0033 ProofBatch0066 ProofBatch0073 ProofBatch0081 ProofBatch0020 ProofBatch0063 ProofBatch0041 ProofBatch0059 ProofBatch0006 ProofBatch0030 ProofBatch0038 ProofBatch0064 ProofBatch0068 ProofBatch0007 ProofBatch0082 ProofBatch0077 ProofBatch0003 ProofBatch0026 ProofBatch0011 ProofBatch0010 ProofBatch0008 ProofBatch0025 ProofBatch0096 ProofBatch0067 ProofBatch0091 ProofBatch0029 ProofBatch0074 ProofBatch0070 ProofBatch0052 ProofBatch0072.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qz2380.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2269 Qz1cbe Qz2093 Qzd Qzf81 Qzfa6 Qz248 Qz136 Qz24e Qz490 Qz1e Qz986 Qzf9c Qzf9d Qz2091 Qz2ef ReachKey Qz30f Qz1d0 Qzf Qzf85 Qz2090.
Import Qz2da Qzb Qz9b Qz226d Qz96.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Definition alive_call(q:prog 64):bool:=match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "is_account_alive")
|_=>false end.
Definition alive_bad:=Eval vm_compute in grow_bad alive_call [] 20.
Definition alive_clear f:=negb(member_name alive_bad f).
Definition unexpected_alive op q:=alive_call q && match q with
|panLang.DecCall _ _ _ [Var Local name] _=>negb(bool_decide(name=masked_operand_name op))
|_=>true end.

Example alive_closed:forallb(excluded_entry alive_call alive_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example funds_alive_scan op:(op=241 \/op=242) ->
donly alive_call alive_clear 8(funds_setup op)=true /\
rrk_check alive_call alive_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true /\
forallb(excluded_entry(unexpected_alive op)alive_clear)(functions guestAst)=true /\
excludes_site(unexpected_alive op)alive_clear(funds_setup op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma funds_alive_operand {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "is_account_alive")args ->
Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(funds_scan op Op)as(Cut & _ & Scan & _).
destruct(funds_alive_scan op Op)as(Only & Check & Closed & No).
assert(Mk:alive_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(chain_reach alive_call alive_clear(masked_operand_name op)alive_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound alive_call alive_clear (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)alive_closed(funds_rest op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)No At)as E.
unfold unexpected_alive in E;rewrite Mk in E.
assert(Args:args=[Var Local(masked_operand_name op)]).
{ destruct site;try discriminate E;destruct Here as(_ & <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs & Av & Look & _).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qz2380.

Module Qz2381.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz505 Qz21dd Qz21e0 Qz2275 Qz2349 Qz233d Qz1f5d Qzd77 Qz12c Qzd Qzb Qz45e Qz96 Qz136 Qz1cce Qz26 Qzd6c Qz11a8 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qza14 Qza1 Qz1e3 Qzf Qz1d85 Qz15 Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem getter_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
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
destruct(account_region_frame input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T (proj1 Cell) RM Sponge target Kp Kb Addr)as(R & High).
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem optional_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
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
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
split.
2:{ unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold gas_cell;apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem alive_record input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\gas_cell z ev 32=gas_cell en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(optional_record input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as(Mid & Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ transitivity(gas_cell y ev 32);[exact(f_equal (fun m=>m (ev+n2w 32)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold gas_cell.
transitivity(memory y (rec+n2w i)%w);[exact(f_equal (fun m=>m (rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
End Qz2381.

Module Qz2382.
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
Import Qz9a8 Qz2c1 Qz2253 Qz9cc Qzd77 Qz1184 Qz116e Qzea8 Qzd0f Qza0.
Import Qz1cd0 Qz21a0 Qz2252 Qz1f5e Qz118b Qzd Qzb Qz45e Qz1a9c Qz26 Qzd6c Qz1886 Qz1e Qz95b Qz1abf Qz1abb Qz1ac1 Qz2ef Qz7ca Qz1d0 Qz1e3 Qzdff Qzd81 Qz1199 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Import Qz2254.
Theorem optional_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
paid_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(paid_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account_optional) s Ms _
s t key ret (reached_root _ _) RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
End Qz2382.

Module Qz2383.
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
Import Qz1f0a Qz1cd1 Qz1f0b Qz1cd5 Qz1cdf Qz1f5c Qz2146 Qz2118 Qz9cc Qz12c Qzd Qz257 Qzb Qz45e Qz26 Qzeba Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz150a Qz1dd Qz1d0 Qz130e Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz819 Qz15 Qz1a0 Qz1ccd.
Import Qz1886.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_paid_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz26.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1e3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz1886.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz2383.

Module Qz2384.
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
Import Qzd80 Qz1a70 Qzd Qzb Qz45e Qz26 Qz1886 Qz1e Qz95b Qz1abf Qz1abb Qz1ac4 Qz2ef Qz7ca Qz1d0 Qz18d2 Qz1e3 Qz1187 Qzd81 Qzf20 Qz1199 Qzf Qz15 Qz1ccd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem optional_reservations input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz15.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz26.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
exact Own.
Qed.
End Qz2384.

Module Qz2385.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz1ce9 Qz21dd Qz1f0c Qz21e0 Qz21a1 Qz21cc Qz2254 Qz21e3 Qz2275 Qz2267 Qz1f5d Qzd77 Qz12c Qzd Qzb Qz45e Qz96 Qz136 Qz1ccf Qz26 Qzd6c Qz11a8 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qza14 Qz1e3 Qzf Qz1d85 Qz15 Qz11ad Qz1a0.
Import Qzd78 Qzd80 Qze6d Qzd7b Qzf0f Qz1180 Qza12 Qz89e Qz84d Qz848 Qz1bd Qzc45 Qze32.
Import Qz2382 Qz2383 Qz234d Qz2384 Qz2147 Qz1cce.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem paid_optional_getter input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
C en ->evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->C z.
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
destruct(optional_read_post input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia) Run)as(Iz & Lz).
assert(R:preserves_regions en z bs tx msg fence first).
{ intros owns Own;exists owns;split;[|auto].
exact(optional_reservations input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM owns Own). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(optional_high_ga input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia) ltac:(lia) U P Run T). }
destruct(proj2(optional_paid_effect input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
pose proof(paid_opt_frame_keys en z _ (proj1 M)Run)as Keys.
pose proof(paid_opt_returns_scratch en z sp ret M Sp Run)as Sz.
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
* intros L I;exact(optional_rows input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(optional_paid_cache input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(buffer_fields_transfer en z ev (Keys _ (or_intror(or_intror(or_intror eq_refl)))) _ Bf).
intros i Off;unfold gas_cell;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in Off.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(paid_opt_heap_grows en z (w2n hp) ret (proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold heap_ptr_at in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qz2385.

Module Qz2386.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz1ce9 Qz21dd Qz1f0c Qz21e0 Qz21a1 Qz21cc Qz2254 Qz21e3 Qz2275 Qz2267 Qz1f5d Qzd77 Qz12c Qzd Qzb Qz45e Qz96 Qz136 Qz1ccf Qz26 Qzd6c Qz11a8 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qza14 Qz1e3 Qzf Qz1d85 Qz15 Qz11ad Qz1a0.
Import Qzd78 Qzd80 Qze6d Qzd7b Qzf0f Qz1180 Qza12 Qz89e Qz84d Qz848 Qz1bd Qzc45 Qze32.
Import Qz2382 Qz2383 Qz234d Qz2384 Qz2147 Qz1cce.
Import Qz9b Qz2385 Qz505 Qza1 Qz2349 Qz30f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem paid_alive input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(paid_optional_getter input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl (or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live) B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(Move y);assumption.
Qed.
End Qz2386.

Module Qz2387.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2380 Qz21e0 Qz2381 Qz2386 Qz2276 Qz21e3 Qz2275 Qz2349 Qz21dc Qz233d Qz2340 Qz2272 Qz226a Qz1f5d Qzd77 Qz1cbe Qzd Qzb Qz157f Qz45e Qz96 Qz136 Qz24e Qzd9f Qz490 Qz26 Qz1eda Qzd6c Qz11a8 Qz1c07 Qzf57 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz1e2 Qzaf Qz9b.
Import Qz12c.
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


Theorem paid_account_site input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->target_location s ev msg bs ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr).
{ refine(sender_argument op h x ev bs site args p ls rt Op Mh Fr Ev At (Sender eq_refl) Here Enter _).
exact(located_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target & Addr & Mode).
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
End Qz2387.

Module Qz2388.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzfa9 Qzd Qz248 Qz2da Qz459 Qz509 Qzfa8 Qz1cf4 Qz1d0 Qz279 Qz1e3 Qzf Qzf85 Qz2092 Qz2090.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Section Route.
Variables (target leaf:prog 64->bool) (allow:funname->bool).
Fixpoint route_to(p:prog 64):option(prog 64):=
if target p then Some p else if leaf p then None else
match p with
|Seq a b=>if excludes_site leaf allow a then route_to b else None
|Dec _ _ _ b=>route_to b
|DecCall _ _ f _ b=>if allow f then route_to b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry leaf allow)(functions guestAst)=true.
Lemma route_to_sound {F} p node:route_to p=Some node ->forall (s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->leaf goal=true ->
exists x,reached p s node x /\reached node x goal t.
Proof.
induction p;intros Scan st last goal C Reach Mark;cbn[route_to]in Scan;
destruct(target _)eqn:Test in Scan;try solve[injection Scan as <-;exists st;split;[constructor|exact Reach]].
all: repeat match type of Scan with context[if ?b then _ else _]=>destruct b eqn:? in Scan end;try discriminate Scan.
all: destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try congruence;
pose proof(child_code _ _ _ _ C Edge)as Cu;
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as Here.
- inversion Edge;subst.
destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with H:excludes_site leaf allow _=true|-_=>pose proof(excluded_reach leaf allow closed _ _ _ _ Cu H Tail);congruence end.
+ destruct(IHp2 Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _,H:allow _=true|-_=>pose proof(excluded_body leaf allow closed _ _ _ _ _ _ C E H)as No end.
pose proof(excluded_reach leaf allow closed _ _ _ _ Cu No Tail);congruence.
+ destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(reached_trans _ _ _ _ _ _ Here A)|exact B].
Qed.
End Route.

Definition price_leaf(q:prog 64):bool:=
wmark(strlit "code_address")q || match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")
|_=>false end.
Definition price_leaf_bad:=Eval vm_compute in grow_bad price_leaf [] 20.
Definition price_leaf_safe f:=negb(member_name price_leaf_bad f).
Example price_leaf_closed:forallb(excluded_entry price_leaf price_leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition actual_price op:=price_and_warm(masked_operand_name op)(lookup_tail op).
Example price_route op:(op=244 \/op=250) ->
route_to price_site price_leaf price_leaf_safe(started_prefix(function_body(launch_fn op)))=Some(actual_price op).
Proof. intros[->| ->];reflexivity. Qed.
End Qz2388.

Module Qz2389.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2093 Qzd Qzb Qz248 Qz136 Qz2da Qz11e8 Qz459 Qz1e Qz986 Qz962 Qz11e9 Qzf9c Qz2091 Qz1cf4 Qz1e5 ReachKey Qz1cf6 Qz1d0 Qz279 Qz1e3 Qzf Qzf85 Qz2092 Qz2090.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section PriceReach.
Variables (m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(excluded_entry m ax)(functions guestAst)=true.
(* Carry the setup invariant and the masked key along the actual reach path through nn priced operand bindings. *)
Lemma price_chain {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
forall p cut(s u:state 64 F) q bound,
nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->
price_entry_state s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->has_word s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->
exists z,reached p s cut z /\reached cut z q u /\mapped z /\
price_entry_state z ev rec root bs pl rows n0 bo arr tx log builder msg fence first /\
(scanned_to key nn p bound=true ->has_word z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as <-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(operand_binding_price _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=guest_table)by exact C.
pose proof(excluded_reach m ax closed _ _ _ _ Ce Off More);congruence.
+ lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:Qz1d0.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
assert(Bind:binding_reaches s(set_var k val(set_locals(locals s)z0))k f args)
by(destruct E as(vs & A & L & _);exists vs,b,ls,rt,val,z0;auto);
pose proof(mapped_preserved _ _ _ _ B M)as Mu;
pose proof(ready_binding s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place (proj1 Ps) Bind)as Pm;
pose proof(operand_binding_lookup_handles s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe (proj1(proj1(proj2(proj2(proj1 Ps))))) Bind (proj2 Ps))as Im;
pose proof(proj1 Ps)as(_ & _ & Stack & _);
pose proof(binding_tracks_to key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;
destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(tracks_to key bound k f)Cut Dn Mu (conj Pm Im) Km More Mark)as(z & Path & Last & Mz & Pz & Kz);
exists z;split;[exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];
cbn[scanned_to];rewrite Price;exact Kz
end end.
Qed.
End PriceReach.

Import ListNotations.
Definition bad_price:=Eval vm_compute in grow_bad price_site [] 20.
Definition outside_price f:=negb(member_name bad_price f).
Example closed_price:forallb(excluded_entry price_site outside_price)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example price_scan op:(op=244 \/op=250) ->
donly price_site outside_price 7(started_prefix(function_body(launch_fn op)))=true /\
rrk_check price_site price_descendants (wlf op) wal (masked_operand_name op)(setup_prefix op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem setup_price_reached {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->frame_record ev ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(started_prefix(function_body(launch_fn op)))e goal x ->price_site goal=true ->
J x /\has_word x(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(price_scan op Op)as(Scan & Check).
destruct(price_chain price_site outside_price (masked_operand_name op) closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr (or_introl eq_refl)
_ _ e x goal false(cut_setup op Op)Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
split.
- exact(reached_price_entry op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr (or_introl eq_refl) Pz Kz Rs Mk).
- exact(proj2(rrk_sound price_site price_descendants (wlf op) wal (masked_operand_name op)(setup_prefix op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)price_spine_checked(setup_prefix op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End Qz2389.

Module Qz238a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz226a Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz248 Qz136 Qz11e8 Qz11a8 Qz11d5 Qz459 Qz509 Qz11ca Qz1e Qz11e9 Qzf9d Qzfa4 Qzfa8 Qz1d51 Qz11d3 Qz30f Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition below_binding(q:prog 64):bool:=
match q with
|DecCall _ _ f _ b=>price_leaf_safe f &&excludes_site price_leaf price_leaf_safe b
|panLang.Call (Some(_,None)) f _=>price_leaf_safe f
|_=>false end.

Lemma only_binding q (s x:S) site:
below_binding q=true ->mapped s ->reached q s site x ->price_leaf site=true ->
site=q /\x=s.
Proof.
intros Scan M At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(a & u & Edge & Tail)];[auto|].
pose proof(proj1 M)as C;pose proof(child_code _ _ _ _ C Edge)as Cu.
assert(No:excludes_site price_leaf price_leaf_safe a=true).
{ destruct Edge;try discriminate Scan.
- destruct kind as[[d [hand|]]|];try discriminate Scan.
exact(excluded_body _ _ price_leaf_closed _ _ _ _ _ _ C H Scan).
- apply andb_true_iff in Scan as[A B].
exact(excluded_body _ _ price_leaf_closed _ _ _ _ _ _ C H A).
- apply andb_true_iff in Scan;exact(proj2 Scan). }
pose proof(excluded_reach _ _ price_leaf_closed _ _ _ _ Cu No Tail);congruence.
Qed.

Lemma binding_checks op:(op=244 \/op=250) ->
below_binding cost_program=true /\below_binding(lookup_tail op)=true /\
below_binding delegated_warm=true /\excludes_site price_leaf price_leaf_safe delegation_charge=true.
Proof. intros[->| ->];vm_compute;auto. Qed.

Lemma charge_site (s x:S) site:
mapped s ->reached (Seq delegation_charge delegated_warm)s site x ->price_leaf site=true ->
site=delegated_warm /\evaluate(delegation_charge,s)=(None,x).
Proof.
intros M At Mark.
destruct(binding_checks 244(or_introl eq_refl))as(_ & _ & Check & No).
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ price_leaf_closed _ _ _ _ (proj1 M)No Tail);congruence.
- assert(Mu:mapped u)by(eapply mapped_preserved;[eassumption|exact M]);destruct(only_binding _ _ _ _ Check Mu Tail Mark)as(-> & ->);auto.
Qed.

Section Exclusion.
Context (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qzd77.builder_region)(msg fence first:word 64).
Local Abbreviation J:=(fun x:S=>price_entry_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first).

Definition missing_key site (x:S):Prop:=
exists f args p ls rt, calls_here site f args /\Qz1d0.entry_call x f args p ls rt /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x) in
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,has_word en(strlit "addr")target /\lookup_key en bs tx target).

Lemma lookup_ready (x:S) k sh name tail key:
mapped x ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
~missing_key (DecCall k sh(strlit "ext_code_of")[Var Local name]tail)x.
Proof.
intros M Handles Word Key (f & args & p & ls & rt & (<- & <-) & (vs & Args & Look & _) & _ & Bad).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
apply(Bad eq_refl).
- match goal with |-lookup_handles ?st _ _ _ _ _ _ _ _ _ _ _ _=>exact(conj(lookup_indexes_data x st _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Handles)eq_refl eq_refl eq_refl)(proj2 Handles)) end.
- exists key;split;[reflexivity|eapply lookup_key_data;[exact Key|reflexivity|reflexivity|reflexivity]].
Qed.

Lemma gate_ready (g x:S) val site:
mapped g ->frame_record ev ->J g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros M Fr (Live & _) Priced Dl Project At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold delegation_gate in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g site x)in Tail.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(? & ? & Impossible & _)];[discriminate Mark|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g site x)in Tail.
destruct(charge_site g x site M Tail Mark)as(-> & Run).
destruct(delegation_charge_key g x ev rec ev bs pl rows n bo arr tx log builder msg fence first key M Fr Fr (or_introl eq_refl) Live Rel Run)as(_ & K & Loc).
intros(f & args & p & ls & rt & (<- & <-) & Enter & Bad & _).
apply(Bad eq_refl);exists key;split;[|exact K].
exact(warm_actual_operand x (strlit "code_address") key p ls rt (mapped_preserved _ _ _ _ Run M) ltac:(unfold has_word;rewrite Loc;exact Word) Enter).
Qed.

Lemma after_price_ready tail (g x:S) val site:
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped g ->frame_record ev ->J g ->
priced_address g ev val ->priced_lookup_key g bs tx val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached (Seq delegation_gate tail) g site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros Op M Fr Entry Placed Pr Dl Project At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- exact(gate_ready u x val site M Fr Entry Placed Dl (Project 1) Tail Mark).
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate M)as Mu.
destruct(only_binding _ _ _ _ (proj1 Op) Mu Tail Mark)as(-> & ->).
destruct Entry as(Live & Ix & Handles).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl) Live Ix Pr Placed Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
pose proof(priced_gate_handles g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl) Live Handles Placed Dl (Project 1) Gate)as Hu.
destruct(proj2 Op)as(rest & ->);unfold actual_code_binding.
refine(lookup_ready u _ _ _ _ key Mu (conj Iu Hu) _ Ku).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.

Lemma after_price_binding tail (mid x:S) val site:
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped mid ->frame_record ev ->J mid ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price tail) mid site x ->price_leaf site=true ->~missing_key site x.
Proof.
intros Op M Fr Entry Placed Pr Dl At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
refine(after_price_ready tail g x val site Op M Fr (price_entry_data mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Entry)
(priced_address_data mid g ev val eq_refl Placed)(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl) _ _ Tail Mark).
- exact Dl.
- intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same.
Qed.
End Exclusion.
End Qz238a.

Module Qz238b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzfa9 Qzd Qz248 Qz2da Qz459 Qz509 Qzfa8 Qz1cf4 Qz1d0 Qz279 Qz1e3 Qzf Qzf85 Qz2092 Qz2090.
Import Qz226d Qz2388 Qz2389 Qz238a Qzf80 Qzf9c Qz1832 Qz24e Qz11d5 Qz986.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.

Definition paid_tail op:=after_warm_tail(funds_rest op).
Definition paid_price op:=price_and_warm(masked_operand_name op)(paid_tail op).

Lemma paid_route op:(op=241 \/op=242) ->
route_to price_site price_leaf price_leaf_safe(funds_setup op)=Some(paid_price op) /\
below_binding(paid_tail op)=true /\
(exists rest,paid_tail op=actual_code_binding rest).
Proof. intros[->| ->];split;[reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]|reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]]. Qed.

Definition paid_before op:=before_mark price_site(funds_rest op).

Lemma paid_spine op:(op=241 \/op=242) ->
checked_binding_spine price_site outside_price(funds_rest op)=true /\
fallthrough_check(before_price_leaf op)before_price_allow(paid_before op)=true /\
keeps_operand_on_descent(masked_operand_name op)(before_price_leaf op)(paid_before op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
End Qz238b.

Module Qz238c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2093 Qzd Qzb Qz248 Qz136 Qz2da Qz11e8 Qz459 Qz1e Qz986 Qz962 Qz11e9 Qzf9c Qz2091 Qz1cf4 Qz1e5 ReachKey Qz1cf6 Qz1d0 Qz279 Qz1e3 Qzf Qzf85 Qz2092 Qz2090.
Import Qz238b Qz226d Qz2389 Qz2e3 Qz1832 Qz1cf3 Qz505 Qzfa9 Qzf80 Qz30f Qza0 Qza1 Qz63c Qz1dd Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Theorem paid_before_entry {F} op(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>price_entry_state x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->evaluate(paid_before op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->J x ->J y).
{ intros x y E;apply(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). }
destruct(paid_spine op Op)as(_ & Checked & Keeps).
refine(operand_leaf_check_sound (paid_before op)s J (masked_operand_name op)(ev+n2w 240)%w Same (before_price_leaf op)before_price_allow _ _ _ Checked Keeps s t(reached_root _ _) Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x y None (path_code _ _ (proj1 M) _ _ At) E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ assert(Orig:q=original_warm(masked_operand_name op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(original_warm_price_entry x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold before_price_allow in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+ destruct Enter as(vs & _ & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in Look.
pose proof(arithmetic_reader_sound 12 f Pure vs body ls rt Look (set_locals ls(dec_clock x)) y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(price_entry_data x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ apply bool_decide_spec in Charge;eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+ apply bool_decide_spec in Cost;eapply gas_price_entry;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem reached_paid_entry {F} op(s x:state 64 F) goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
price_entry_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->
reached(funds_rest op)s goal x ->price_site goal=true ->price_entry_state x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _ (proj1(paid_spine op Op)) s x goal (proj1 M) At Mark)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & Mem).
pose proof(paid_before_entry op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(price_entry_data t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(Qz63c.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.

Lemma paid_price_scan op:(op=241 \/op=242) ->
donly price_site outside_price 8(funds_setup op)=true /\
rrk_check price_site outside_price (fun _=>true)(fun _=>true)(masked_operand_name op)(funds_rest op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem paid_price_reached {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->frame_record ev ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(funds_setup op)e goal x ->price_site goal=true ->
J x /\has_word x(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(funds_scan op Op)as(Cut & _ & Sc & _).
destruct(paid_price_scan op Op)as(Scan & Check).
destruct(price_chain price_site outside_price (masked_operand_name op) closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr (or_introl eq_refl)
_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Sc).
split.
- exact(reached_paid_entry op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr (or_introl eq_refl) Pz Kz Rs Mk).
- exact(proj2(rrk_sound price_site outside_price (fun _=>true)(fun _=>true) (masked_operand_name op)(funds_rest op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)closed_price(funds_rest op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End Qz238c.

Module Qz238d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz226f Qz2271 Qz226a Qz1f5d Qzd77 Qzd Qzb Qz157f Qzfa6 Qz362 Qz45e Qz200 Qz136 Qzd9f Qz490 Qz26 Qzd6c Qz11a8 Qz1c07 Qz1e Qze13 Qz11e9 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qz279 Qz1e3 Qzf Qz15 Qza01 Qz1e2.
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

Definition setup_lookup_failure (start d:S) op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f0 /\
reached Qz15.entry_call start(function_body f0)h /\reached frame_dispatch_call d(function_body f0)h /\
state_frame h=state_frame s /\
active_child s ev /\frame_record ev /\w2n rec+104<=w2n ev /\
copy_clear ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\calls_here site f args /\
reached(started_prefix(function_body f0))h site x /\C ev rec a x /\
Qz1d0.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x) in
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,has_word en(strlit "addr")target /\lookup_key en bs tx target) /\~C ev rec a z.

Lemma reduce_lookup input ctxt s0 k sys d op lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_key_order bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
setup_leaf_failure s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->
setup_lookup_failure start d op.
Proof.
intros D start main Sys Dispatch U P Time Sponge KeyGap After Order Layout
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Lost).
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
intros -> en Idx (target & Addr & Mode);apply Lost.
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Handler.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
exact(proj1(lookup_setup_context input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode
(setup_read s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live) Idx Run)).
Qed.
End Loss.
End Qz238d.

Module Qz238e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd Qzf81 Qzb Qzfa2 Qz1d4f Qz45e Qz136 Qz11e8 Qz26 Qz11a8 Qz11ce Qz11ca Qz1e Qze13 Qz2ef Qz7ca Qzfa4 Qz1d0 Qz432 Qz1e3 Qzf Qz1d4e Qz15 Qz1e2 Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.
Theorem pricing_return_state input ctxt s0 k sys en z lower orig val ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys cost_program en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let J:=fun u=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
frame_record ev ->J en ->has_word en(strlit "addr")orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(cost_program,en)=(Some(panSem.Return val),z) ->
J z /\priced_address z ev val /\priced_lookup_key z bs tx val.
Proof.
intros D start main Sys RealPrice U Saved Time Floor Order J Fr (Live & Ix & Handles) Aen High Fit Call.
pose proof(reached_root main sys)as Active.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys RealPrice))as Ms.
set(P:=fun u:state 64 HostMemory.HostMemory=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first).
assert(PriceEntry:forall pc l sh v z,Qz1d0.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms:code en=guest_table) Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(reached_initialized_ext_setup input ctxt s0 k sys sys (set_locals l(dec_clock en)) y orig v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry]) U Saved Time Floor (lookup_indexes_data en (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Arg0 (or_introl(conj High Fit)) Fr Fr (N.le_refl _) (message_setup_same en (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact Hy|]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,Qz1d0.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(delegation_price_handles en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(PriceEntry pc l sh v y Entry E))).
pose proof(delegation_from_code en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Pz.
pose proof(delegation_returns_placed_address en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Placed.
destruct(initialized_priced_lookup input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active RealPrice) U Saved Time Floor (lookup_indexes_data en en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Aen High Fit Call)as(Iz & Pr).
exact(conj(conj Pz(conj Iz Hz))(conj Placed Pr)).
Qed.
End Qz238e.

Module Qz238f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238d Qz2389 Qz2388 Qz238a Qz238e Qz226a Qzd77 Qzd Qzb Qz157f Qzfa2 Qz45e Qz200 Qz96 Qz136 Qz11e8 Qzd9f Qz26 Qz459 Qz1ae7 Qz11ca Qz1e Qze13 Qz2ef Qz7ca Qzfa4 Qzfa8 Qz1cf4 Qz30f Qz1d0 Qza1 Qz279 Qz1e3 Qzf Qz15 Qzf85 Qz1e2 Qz2092 Qzaf Qz9b.
Import Qzfa9 Qz24e Qz11d5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.

Lemma pricing_ready input ctxt s0 k sys h s x f0 mark name tail site lower ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(below_binding tail=true /\exists rest,tail=actual_code_binding rest) ->mapped h ->frame_record ev ->
let J:=fun u:state 64 HostMemory.HostMemory=>price_entry_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J s ->has_word s name(ev+n2w 240)%w ->
reached(before_mark mark(function_body f0))h(price_and_warm name tail)s ->
reached(price_and_warm name tail)s site x ->price_leaf site=true ->
~missing_key ev bs pl rows n bo arr tx log builder msg fence first site x.
Proof.
intros D start main Sys Handler U P Time Floor Order Op Mh Fr J Js Orig Price At Mark.
pose proof(path_mapped _ _ _ _ Mh Price)as M.
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz1d0.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Look)as ->;
set(en:=set_locals ls(dec_clock s))in *;
assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look];reflexivity);
assert(Je:J en)by exact(price_entry_data s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Js).
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244(or_introl eq_refl))) (M:mapped en) Tail Mark)as(-> & ->).
exact(lookup_ready ev bs pl rows n bo arr tx log builder msg fence first en (strlit "code")(Comb[One;One])(strlit "addr")cost_validate orig M(proj2 Je) Aen (or_introl Range)).
- assert(Real:reached main sys cost_program en).
{ destruct(reached_cut_call mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local name] Handler Price (conj eq_refl eq_refl))as(a & R & Here).
eapply reached_child;[exact R|];destruct a;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Run end.
destruct(pricing_return_state input ctxt s0 k sys en _ lower orig _ ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Real U P Time Floor Order Fr Je Aen (proj1 Range)(proj2 Range)Run)as(Jz & Placed & Pr).
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end.
match type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
refine(after_price_binding ev rec bs pl rows n bo arr tx log builder msg fence first tail mid x rv site Op (mapped_preserved _ _ _ _ Run M) Fr
(price_entry_data z mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Jz)
(priced_address_data z mid ev rv eq_refl Placed)(priced_lookup_key_data z mid _ _ _ Pr eq_refl eq_refl eq_refl) _ Tail Mark)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem lookup_failure_impossible input ctxt s0 k sys s d op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call d ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
~setup_lookup_failure s bs pl rows n bo arr tx log buf address msg fence first lo start d op.
Proof.
intros D start main builder Sys Dispatch U P Time Floor Order Arena
(Ix & (child & r & aa & ak & _ & _ & _ & (E' & _) & Linked) & _)
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Bad & Lost).
unfold active_child in E',Ev;rewrite Ev in E';injection E' as <-.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Mark:price_leaf site=true).
{ destruct Names as[W| ->].
- rewrite(proj1(Site W));reflexivity.
- unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_route opcode Op)
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
(proj1 Cell)(ex_intro _ aa(ex_intro _ ak Linked)))Ix)). }
destruct(setup_price_reached opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x (launch_fn opcode) started_mark (masked_operand_name opcode) (lookup_tail opcode) site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
(reached_trans _ _ _ _ _ _ Dispatch LocalHit) U P Time Floor Order
(conj(proj1(proj2(binding_checks opcode Op)))(ex_intro _ _ (handler_code_binding opcode Op))) Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold Bad))).
Qed.
End Qz238f.

Module Qz2390.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz238c Qz238b Qz2275 Qz2388 Qz238f Qz238a Qz233d Qz226a Qzd77 Qz1cbe Qz12c Qzd Qz157f Qz13eb Qz13e3 Qz45e Qz96 Qz136 Qz11e8 Qz24e Qz490 Qz26 Qzf57 Qz11f0 Qz1e Qze13 Qz11e9 Qz2ef Qz7ca Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz1d49 Qz15 Qzf85 Qz1e2 Qzaf.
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


Definition paid_priced_sites (h:S) f0 ev:Prop:=
forall site x,reached(before_mark funds_mark(function_body f0))h site x ->price_leaf site=true ->
~missing_key ev bs pl rows n bo arr tx log builder msg fence first site x.

Theorem paid_sites_at input ctxt s0 k sys h op ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let f0:=opcode_decl op in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->mapped h ->state_frame h=state_frame s ->guest_arenas s ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
frame_record ev ->executing_stack_state s ev rec ->paid_priced_sites h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix Fr Live0 site x At Mark.
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live0 Root)Ix)). }
destruct(paid_price_reached op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x f0 funds_mark (masked_operand_name op) (paid_tail op)
site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order
(proj2(paid_route op Op)) Mh Fr Js Orig Price Tail Mark).
Qed.
End Loss.

Lemma funds_record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz1d0.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run (target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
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
split.
2:{ unfold gas_cell.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run). }
intros i I;unfold gas_cell.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.
End Qz2390.

Module Qz2391.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz2331 Qz2387 Qz21e3 Qz2275 Qz2349 Qz233e Qz2390 Qz21dc Qz226c Qz2388 Qz2270 Qz233d Qz234a Qz21e1 Qz225a Qz225b Qz226a Qz21e2 Qz1f5d Qzd77 Qz1cbe Qz12c Qzd Qz157f Qzfa6 Qzfa2 Qz13e3 Qz45e Qz136 Qz2da Qz24e Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz487 Qz1f40 Qzf33 Qzf57 Qz1e Qze13 Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qzf85 Qz1e2 Qz2090 Qzaf Qzb4.
Import Qz489 Qz96 Qz483.
Import Qz233f Qz1cc6.
Import Qz237a.
Import Qz1c07 Qz362 Qz21e0.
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


Definition creation_buffers (h:S) early second ev rec watch:Prop:=
pair_rule (creation_cut early second) h (fun x=>Live ev rec watch x /\record_words s x rec).

Definition create_extra_steps (h:S) second ev rec watch:Prop:=
forall site f args,(second=false /\f=strlit "get_account") ->calls_here site f args ->
forall x p ls rt v z,reached(creation_prefix second)h site x ->
Live ev rec watch x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->finish_or_error v ->
Live ev rec watch z /\record_words x z rec.

Lemma creation_joint (start h pre:S) early second r ev rec watch:
code start=guest_table ->
reached Qz15.entry_call start
(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
mapped h ->state_frame h=state_frame s ->
evaluate(creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->creation_buffers h early second ev rec watch ->create_extra_steps h second ev rec watch ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Pair Extra.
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

set(a:=watch)in *.
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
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
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h early second Mh _ Pair h r pre (reached_root _ _) InitH Run Flow).
intros site f args Name Here x p ls rt v z Visit (I0 & Rx) Enter Body Good.
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|Other].
2:{ destruct(Extra site f args Other Here x p ls rt v z Visit I0 Enter Body Good)as(Lz & W).
exact(conj Lz(record_trans s x z rec Rx W)). }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(record_trans s x z rec Rx);exact(record_extend start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End Qz2391.

Module Qz2392.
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
Import Qzd80 Qz20ce Qz20d1 Qz1f6b Qz12c Qz172c Qz172b Qz170b Qz1a9c Qz1f6e Qz1b53 Qz1b20 Qzd6c Qz281 Qz1210 Qzdff Qzd81 Qzf Qz819 Qza12.
Import Qz20d4 Qz21e0 Qz21dc Qz21e3 Qz21dd Qz233d Qz1a70 Qz225a Qz1cd5 Qz1cdf Qz1f5e Qzd77 Qz136 Qz483 Qzd9f Qz45e Qz1a0 Qz1ccc Qz13e3 Qz13e0 Qz1c07 Qz1b2b Qzfc5 Qzaf Qz1ce7 Qz1212 Qz1211 Qz848 Qz89e Qz118b Qz1189 Qzd7b Qzc45 Qzf57 Qz2331 Qz9b Qzf0e Qz96 Qz769.
Import Qz2360 Qz2362 Qz2364 Qz2363 Qz1f5d Qz2275 Qz234a Qz2391 Qz233f Qz2379 Qz237e Qz1e Qz1d0 Qzb Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem fresh_context x z hp stop:
fresh_output x z hp stop ->Live x ->Live z.
Proof.
intros Out ((((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) & W).
destruct(fresh_stack x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:startup_stack z ev rec)by exact(proj1(proj1 CellZ)).
destruct(fresh_tables x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[|exact(record_trans s x z rec W Wz)].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(regions_compose s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(target_trans s x z ev msg Target Fields))).
split.
+ intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After (Rows L Seed)).
+ destruct Layout as(ws & item & L & Work & _ & _ & _ & C & _).
intros w q key K.
exact(fresh_cache_all x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.

Definition output_footprints (h:S) second:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached (creation_prefix second) h(panLang.Call(Some(None,None))f args)en ->
Live x ->heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
w2n hp+w2n size<=w2n(heap_next hp size) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->has_word en k hp ->
Qz1d0.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->
fresh_output x z hp (heap_next hp size).

Theorem buffers_from_footprints h early second:
mapped h ->output_footprints h second ->
creation_buffers s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch.
Proof.
intros M Steps;apply(pair_from_output _ h Live M).
intros k size f args x hp en b ls rt val z Fill Visit I H Max Room Mem Gl D B Key Enter Run.
refine(fresh_context x z hp (heap_next hp size) _ I).
refine(Steps k size f args x hp en b ls rt val z Fill (Qz237a.cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound.
Qed.
End Prefix.
End Qz2392.

Module Qz2393.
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
Import Qzd80 Qz20ce Qz20d1 Qz1f6b Qz12c Qz172c Qz172b Qz170b Qz1a9c Qz1f6e Qz1b53 Qz1b20 Qzd6c Qz281 Qz1210 Qzdff Qzd81 Qzf Qz819 Qza12.
Import Qz20d4 Qz21e0 Qz21dc Qz21e3 Qz21dd Qz233d Qz1a70 Qz225a Qz1cd5 Qz1cdf Qz1f5e Qzd77 Qz136 Qz483 Qzd9f Qz45e Qz1a0 Qz1ccc Qz13e3 Qz13e0 Qz1c07 Qz1b2b Qzfc5 Qzaf Qz1ce7 Qz1212 Qz1211 Qz848 Qz89e Qz118b Qz1189 Qzd7b Qzc45 Qzf57 Qz2331 Qz9b Qzf0e Qz96 Qz769.
Import alist.
Import extra.
Import Qz2360 Qz2379 Qz237e Qz170c Qz1032 Qz1031 Qz1e4 Qzd5 Qz1d0 Qzb Qz1e.
Import Qz237f Qz2392 Qz233f Qz237a Qz2391 Qzd Qz45d Qz428 Qz257 Qz2ef Qz1e3 Qz2275.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Lemma creation_scratch (h en:S) second site:
mapped h ->Scratch h ->reached(creation_prefix second)h site en ->Scratch en.
Proof.
intros M (St & Pad & Bounds) R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_prefix second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_prefix second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h site en(proj1 M)(proj1 Q)R))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h site en(proj1 M)(proj2 Q)R))as B.
unfold keccak_scratch_layout;rewrite A,B;auto.
Qed.

Definition address_frame (fn:decl 64):Prop:=
forall (e z:S) hp stop ret,
mapped e ->Scratch e ->heap_ptr_at e stop ->aligned 3 stop ->
w2n sponge_frontier<=w2n hp ->w2n hp+24<=w2n stop ->w2n stop<=w2n heap_limit ->
has_word e(strlit "out")hp ->
evaluate(function_body fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.

Theorem address_frames_suffice (s h:S) bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second:
mapped h ->Scratch h ->w2n sponge_frontier<=w2n bs ->
address_frame guestFn_compute_contract_address ->address_frame guestFn_compute_create2_contract_address ->
output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second.
Proof.
intros M Layout Floor OneAddr TwoAddr k size f args x hp en b ls rt val z Fill Visit I P Cap Room Mem Gl D B Key Enter Run.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch h en second _ M Layout Visit)as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Low:w2n sponge_frontier<=w2n hp).
{ destruct I as(((_ & _ & (Ix & _) & _) & _) & _).
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q & old & fresh & warm & (H & _ & _ & T & F & A & Top & FH & _) & _).
pose proof(heap_fold x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(OneAddr e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Low Room Cap Dest Run).
- exact(TwoAddr e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Low Room Cap Dest Run).
Qed.
End Qz2393.

Module Qz2394.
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
Import alist.
Import extra.
Import Qzd Qz257 ProtectedGlobal Qzf Qz1a0.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Definition helpers:=List.map strlit
["trap_with";"heap_mark";"heap_release";"alloc";"memcpy";"memzero";
"keccak256";"keccak_absorb_block";"keccak_f1600";"rlp_be_len";"rlp_put_be";
"rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";
"rlp_encode_word";"rlp_encode_list_header"].
Definition allow f:=existsb(fun k=>bool_decide(k=f))helpers.

Fixpoint heap_only(q:prog 64):bool:=
match q with
|Seq a b|If _ a b=>heap_only a &&heap_only b
|While _ b|Dec _ _ _ b=>heap_only b
|DecCall _ _ f _ b=>allow f &&heap_only b
|panLang.Call None f _|panLang.Call(Some(None,None))f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f
|panLang.Call _ _ _=>false
|Assign Global dst _=>bool_decide(dst=strlit "heap_ptr")
|Assign Local _ _=>true
|_=>elementary_global_frame(strlit "heap_ptr")q
end.

Lemma heap_only_sound k:k<>strlit "heap_ptr" ->
forall q,heap_only q=true ->keeps_key k allow q=true.
Proof.
intros Ne q;induction q;cbn[heap_only keeps_key elementary_global_frame];intro A;try discriminate A;try reflexivity;
try solve[auto|apply andb_true_iff in A;apply andb_true_iff;intuition].
- destruct v;[reflexivity|];apply bool_decide_spec in A;subst;apply bool_decide_spec;congruence.
- destruct o as[[[[[|] key]|][b|]]|];try discriminate A;now rewrite A.
Qed.

Definition heap_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allow(fst item)) ||heap_only(fst(snd(snd item))).
Lemma address_heap_check:
forallb heap_entry(functions guestAst)=true /\
heap_only(function_body guestFn_compute_contract_address)=true /\
heap_only(function_body guestFn_compute_create2_contract_address)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem address_globals {F}(s t:state 64 F)fn hp r:
(fn=guestFn_compute_contract_address \/fn=guestFn_compute_create2_contract_address) ->
code s=guest_table ->heap_ptr_at s hp ->heap_ptr_at t hp ->
evaluate(function_body fn,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C P T Run;apply fmap_ext;intro k.
destruct(decide(k=strlit "heap_ptr"))as[->|Ne];[exact(eq_trans T(eq_sym P))|].
destruct address_heap_check as(Closed & A & B).
assert(Ok:forallb(Qz257.entry_ok k allow)(functions guestAst)=true).
{ apply forallb_forall;intros item I;pose proof(proj1(forallb_forall _ _)Closed item I)as H.
unfold heap_entry in H;unfold Qz257.entry_ok;apply orb_true_iff in H;apply orb_true_iff.
destruct H as[H|H];[now left|right;now apply heap_only_sound]. }
exact(run_keeps_key k allow Ok (function_body fn,s) C
(heap_only_sound k Ne (function_body fn) ltac:(destruct Kind as[->| ->];assumption))r t Run).
Qed.
End Qz2394.

Module Qz2395.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import Qz7ba Qz2c1 Qzd Qz1804 Qz1806 Qz1809 Qzb Qz197 Qz3d6 Qz96 Qz1ee Qz3c6 Qz11 Qz422 Qz424 Qz428 Qz8e Qzb0 Qz1d5 Qz3de Qz3d4 Qzf Qz99 Qz3d8 Qzd6 Qz1a0 Qz1e2 Qz3dd Qz3d9 Qzc7 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(** The CREATE encoding arena lies between live heap cells and the scratch stack. *)
Definition outside_arena (frame:heap_assertion)(base:word 64):=
forall a,cells frame a ->w2n a+8<=w2n base \/ w2n heap_limit<=w2n a.

Theorem region_digest_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 contract_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(contract_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.

Lemma region_header_store {F}(s t:state 64 F) buf width:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(contract_header_call,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf \/ w2n buf+18<=w2n a ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s contract_hash_input=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width))) in Hl;unfold contract_hash_input;cbn [eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[contract_hash_input;loc "payload"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite Dst in Args;destruct(eval s(loc "payload")) as[v|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9) by(apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width) by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(returning_list_header st z dst rv C ltac:(unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ltac:(lia) Body) as(k & K & _ & G & Mem) end.
split;[exact G|intros a L;apply Mem;lia].
Qed.

Theorem region_header_digest {F}(s t:state 64 F) buf payload h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "payload")payload ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_header_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(loc "payload")=Some(ValWord payload)) in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s)) z _ C Measure) as Data.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")payload) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z payload result C L Measure) as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
destruct(returning_sequence contract_header_call _ _ _ _ eq_refl Next) as(u & Store & Tail).
destruct(region_header_store b u buf width Cb ltac:(apply bind_other;[discriminate|exact Buf]) ltac:(apply bind_same) Small BufRoom Store) as(G & Keep).
assert(Gu:globals u=globals s) by exact(eq_trans G (f_equal snd Data)).
pose proof(discard_call_locals _ _ _ _ Store) as Loc.
apply(region_digest_allocation u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) Cb).
- unfold heap_ptr_at;rewrite Gu;exact Hp.
- exact Fit.
- unfold keccak_scratch_layout;rewrite Gu;exact Layout.
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(holds_local frame (memory b) (memory u));[intros a A;apply Keep;specialize(Low a A);lia|].
change(holds frame(memory z));rewrite (f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.

Theorem region_nonce_digest {F}(s t:state 64 F) p buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p<=w2n buf+30 ->w2n p+9<=dimword 64 ->w2n buf+64<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_nonce_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(returning_sequence contract_word_call _ _ _ _ eq_refl Run) as(v & Call & Rest).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Rest) as(u & Advance & Pay).
assert(Emit:evaluate(emit_word(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq contract_word_call cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(word_emission_range s u p (loc "nonce") C P Pr Emit) as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay) as(val & last & Sub & Tail & ->).
destruct(op_returns_word _ _ _ _ Sub) as(payload & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit) C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
apply(region_header_digest b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(heap_ptr_at u h);unfold heap_ptr_at;rewrite G;exact Hp.
- change(keccak_scratch_layout u st pad frontier);unfold keccak_scratch_layout;rewrite G;exact Layout.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "buf") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply bind_same.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "out") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Out.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "mark") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(holds_local frame (memory s) (memory u));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.

Theorem region_bytes_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")(buf+n2w 9)%w ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_address_bytes,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w) in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(loc "addr")) as[arg|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9) by(unfold p;apply frame_slot_offset;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) result C D Nn ltac:(vm_compute;discriminate) ltac:(lia) Encode) as(k & Bound & -> & G & Writes).
change(1<=k<=21) in Bound.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Next) as(u & Advance & Tail).
destruct(advance_by_width s z u p k P Advance) as(NextP & Gu & Mu).
assert(Glob:globals u=globals s) by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
apply(region_nonce_digest u last (p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Glob;exact Hp.
- unfold keccak_scratch_layout;rewrite Glob;exact Layout.
- unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Buf].
- unfold has_word;rewrite(framed_sound (strlit "out") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite(framed_sound (strlit "mark") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Mark].
- rewrite Mu;apply(holds_local frame (memory s) (memory z));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.

Theorem region_address_preserves_journals {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 64) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next) as(v & end_ & V & Tail & ->).
assert(Buf:has_word b(strlit "buf")hp) by apply bind_same.
change(eval b(increment(strlit "buf")(n2w 9))=Some v) in V;rewrite(increment_eval _ _ _ _ Buf) in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a) in * end.
apply(region_bytes_digest u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals u) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals u) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_other;[discriminate|exact Buf].
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold u,b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016) in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u) with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qz2395.

Module Qz2396.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import Qz507 Qz2c1 Qz2395 Qzd Qz1804 Qzb Qz197 Qz3c6 Qz506 Qz648 Qz11 Qz422 Qz424 Qz428 Qzb0 Qz1d5 Qzf Qz1a0 Qz1d4 Qz9b Qz5e7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition create2_digest_binding:=match find_binding(strlit "h")(function_body guestFn_compute_create2_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition create2_digest_tail:=match create2_digest_binding with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition create2_hash_call:=discard "keccak256"[loc "buf";Const(n2w 85);loc "h"].
Lemma create2_digest_shape:create2_digest_binding=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]create2_digest_tail /\
create2_digest_tail=Seq create2_hash_call(Seq contract_copy_call(heap_scope_exit(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem create2_digest_frame {F}(s t:state 64 F) ret st pad h out mark frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "h")h ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->hash_permissions frame st pad h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(create2_digest_tail,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 create2_digest_shape) in Run.
destruct(returning_sequence create2_hash_call _ _ _ _ eq_refl Run) as(u & Hash & After).
destruct(returning_sequence contract_copy_call _ _ _ _ eq_refl After) as(v & Copy & Done).
unfold heap_scope_exit in Done;destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl Done) as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) as Cv.
destruct(hash_call_length_operand s u _ _ _ C Hash) as(len & Len).
pose proof(word_keccak_call_frame s u (loc "buf") (Const(n2w 85)) (loc "h") st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own) as Hashed.
pose proof(discard_call_locals _ _ _ _ Hash) as Lu;pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact Out).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v (loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20)) out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Ro Copy) as Writes.
destruct(release_mark_effect v z mark Cv Mv Release) as(_ & Mem & G).
apply returned_empty_locals in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(frame_byte_range u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem create2_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(create2_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 create2_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(create2_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.
End Qz2396.

Module Qz2397.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import Qz2c1 Qz2395 Qz2396 Qzb Qz96 Qz3c6 Qz648 Qz11 Qz422 Qz424 Qz1c2d Qz428 Qzd5 Qz1d5 ProtectedGlobal Qzf Qz1a0 Qz12ca Qz9b Qz5e7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma copy_globals {F}(s t:state 64 F) args:
code s=guest_table ->evaluate(discard "memcpy" args,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_ext;intro key.
assert(K:routine_keeps_global key 3(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(routine_keeps_global_sound key 3)(discard "memcpy" args)K s t None C E).
Qed.

Definition buf_byte:=StoreByte(loc "buf")(Const(n2w 255)):prog 64.
Definition buf_addr:=discard "memcpy"[increment(strlit "buf")(n2w 1);loc "addr";Const(n2w 20)].
Definition buf_salt:=discard "memcpy"[increment(strlit "buf")(n2w 21);loc "salt";Const(n2w 32)].
Definition buf_hash:=discard "keccak256"[loc "code";loc "n";increment(strlit "buf")(n2w 53)].
Definition buf_body:=Seq buf_byte(Seq buf_addr(Seq buf_salt(Seq buf_hash create2_digest_binding))).

Lemma buffer_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
w2n out+20<=dimword 64 ->w2n buf+96<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(buf_body,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Cap Layout Buf Out Mark Room Size High Low Sep Own Run.
unfold buf_body in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(buf_byte,s))as[[o|] u]eqn:Byte;[injection Run as -> _;exact(False_rect _ (storebyte_no_return _ _ _ _ _ Byte))|].
rename Run into R1.
destruct(returning_sequence buf_addr _ _ _ _ eq_refl R1)as(v & Addr & R2).
destruct(returning_sequence buf_salt _ _ _ _ eq_refl R2)as(w & Salt & R3).
destruct(returning_sequence buf_hash _ _ _ _ eq_refl R3)as(x & Hash & Tail).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Byte) C)as Cu.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Addr) Cu)as Cv.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Salt) Cv)as Cw.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Cw)as Cx.
destruct(byte_write_range (loc "buf") (Const(n2w 255)) s u buf (w2n buf) 1 Buf ltac:(lia) Byte)as(Lu & Gu & Wu).
pose proof(eq_trans(discard_call_locals _ _ _ _ Addr) Lu)as Lv.
pose proof(eq_trans(discard_call_locals _ _ _ _ Salt) Lv)as Lw.
pose proof(eq_trans(discard_call_locals _ _ _ _ Hash) Lw)as Lx.
pose proof(eq_trans(copy_globals _ _ _ Cu Addr)Gu)as Gv.
pose proof(eq_trans(copy_globals _ _ _ Cv Salt)Gv)as Gw.
pose proof(eq_trans(keccak_call_globals _ _ _ _ Cw Hash)Gw)as Gx.
assert(Bu:has_word u(strlit "buf")buf)by(unfold has_word;rewrite Lu;exact Buf).
assert(Bv:has_word v(strlit "buf")buf)by(unfold has_word;rewrite Lv;exact Buf).
assert(Bw:has_word w(strlit "buf")buf)by(unfold has_word;rewrite Lw;exact Buf).
pose proof(w2n_lt h)as Hlim.
assert(P1:w2n(buf+n2w 1)%w=w2n buf+1)by(apply frame_slot_offset;lia).
assert(P2:w2n(buf+n2w 21)%w=w2n buf+21)by(apply frame_slot_offset;lia).
assert(P3:w2n(buf+n2w 53)%w=w2n buf+53)by(apply frame_slot_offset;lia).
pose proof(copy_call_range u v _ (loc "addr") (Const(n2w 20)) _ 20 Cu (increment_eval _ _ _ (n2w 1) Bu) eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Addr)as Wv.
pose proof(copy_call_range v w _ (loc "salt") (Const(n2w 32)) _ 32 Cv (increment_eval _ _ _ (n2w 21) Bv) eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Salt)as Ww.
apply(create2_allocation x t h mark out st pad frontier ret frame);[exact Cx| |exact Cap| | | |exact Room|exact High| |exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Gx;exact Hp.
- unfold keccak_scratch_layout;rewrite Gx;exact Layout.
- unfold has_word;rewrite Lx;exact Out.
- unfold has_word;rewrite Lx;exact Mark.
- intros a A;specialize(Low a A);lia.
- destruct(hash_call_length_operand w x _ _ _ Cw Hash)as(n & Nn).
assert(K:keccak_scratch_layout w st pad frontier)by(unfold keccak_scratch_layout;rewrite Gw;exact Layout).
destruct K as(St & Pad & As & Ap & Left & Right);pose proof(w2n_lt frontier).
refine(word_keccak_call_frame w x _ _ _ st pad (buf+n2w 53)%w n Cw St Pad (increment_eval _ _ _ _ Bw) Nn As Ap ltac:(lia) ltac:(lia) ltac:(lia) Hash frame _ _).
+ unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a A [L R];specialize(High a A);specialize(Low a A);lia.
+ apply(holds_local frame (memory s) (memory w));[|exact Own].
intros a A;specialize(Low a A);rewrite Ww,Wv,Wu;[reflexivity|lia..].
Qed.
End Qz2397.

Module Qz2398.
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
Import alist.
Import extra.
Import Qz2393 Qz2394 Qz2395 Qz45e Qz422 Qzf Qz14b3 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition watched_address (hp a:word 64):Prop:=
w2n sponge_frontier<=w2n a /\ (w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a).

Theorem create_address_frame:address_frame guestFn_compute_contract_address.
Proof.
intros e z hp stop ret (C & _) Layout H _ Floor Room Cap Out Run.
set(frame:=sender_snapshot(watched_address hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(region_address_preserves_journals e z stop hp sponge_state_address sponge_pad_address
sponge_frontier ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(watched_address hp a)in A;unfold watched_address in A;lia)
ltac:(intros a A D;change(watched_address hp a)in A;unfold watched_address in A;unfold overlaps_bytes in D;lia)
ltac:(intros a A;reflexivity) Run)as(Keep & Ptr).
split;[exact(address_globals e z _ stop _ (or_introl eq_refl) C H Ptr Run)|].
change(forall a,watched_address hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold watched_address in Keep;change(w2n heap_limit)with scratchStart in *;intros;apply Keep;lia.
Qed.
End Qz2398.

Module Qz2399.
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
Import alist.
Import extra.
Import Qz2393 Qz2394 Qz2395 Qz2397 Qz2398 Qzd Qzb Qz197 Qz45e Qz1ee Qz3c6 Qz422 Qz428 Qzb0 Qz3d4 Qzf Qz14b3 Qz1a0 Qz1e2 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem create2_preserves_region {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->outside_arena frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_create2_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 96) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 96)) in *;change(w2n hp+96<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
apply(buffer_digest b last hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals b) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals b) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- exact Space.
- exact High.
- exact Low.
- exact Sep.
- change(memory b) with(memory z);rewrite Mem;exact Own.
- exact Next.
Qed.

Theorem create2_address_frame:address_frame guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret (C & _) Layout H _ Floor Room Cap Out Run.
set(frame:=sender_snapshot(watched_address hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(create2_preserves_region e z stop hp sponge_state_address sponge_pad_address
sponge_frontier ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(watched_address hp a)in A;unfold watched_address in A;lia)
ltac:(intros a A D;change(watched_address hp a)in A;unfold watched_address in A;unfold overlaps_bytes in D;lia)
ltac:(intros a A;reflexivity) Run)as(Keep & Ptr).
split;[exact(address_globals e z _ stop _ (or_intror eq_refl) C H Ptr Run)|].
change(forall a,watched_address hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold watched_address in Keep;change(w2n heap_limit)with scratchStart in *;intros;apply Keep;lia.
Qed.
End Qz2399.

Module Qz239a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz505 Qz2399 Qz2398 Qz237c Qz2379 Qz233f Qz2378 Qz237f Qz237a Qz185a Qz257 Qzb Qz18d8 Qz186a Qz170b Qz45e Qz24e Qz428 Qz1cc6 Qz1d1 Qz1e Qzfa Qz2ef Qz1d0 Qz45d Qzf Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Definition ca_tail second:=bind_cont(ca_node second).
Definition ca_fn second:=if second:bool then strlit "compute_create2_contract_address" else strlit "compute_contract_address".
Definition ca_args second:=match ca_tail second with Seq(panLang.Call _ _ args)_=>args|_=>[] end.
Definition ca_rest second:=match ca_tail second with Seq _ rest=>rest|_=>panLang.Skip end.

Lemma ca_writer_shape second:
ca_tail second=Seq(panLang.Call(Some(None,None))(ca_fn second)(ca_args second))(ca_rest second) /\
fills_output(strlit "ca")(n2w 24)(ca_fn second)(ca_args second)=true /\
arithmetic_read_only(arithmetic_reader 5)(before_mark create_mark(ca_rest second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem address_tail_frame (en u:S) ca second:
let stop:=heap_next ca(n2w 24)in
mapped en ->Scratch en ->heap_ptr_at en stop ->w2n sponge_frontier<=w2n ca ->
w2n ca+24<=w2n stop ->w2n stop<=w2n heap_limit ->has_word en(strlit "ca")ca ->
caller_path create_mark(creation_binding second)u(ca_tail second)en ->
writer_cells en u ca.
Proof.
intros stop M ScratchEn Hp Floor Room Cap Key Path.
destruct(ca_writer_shape second)as(Shape & Fill & Check).
rewrite Shape in Path.
destruct(Qz18d8.path_seq _ _ _ _ _ _ Path eq_refl)as(mid & Write & Tail).
destruct(before_mark_frame _ _ _ _ _ Tail)as(last & End & SF).
pose proof(mapped_preserved _ _ _ _ Write M)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ Check mid last _ (proj1 Mm)End)as Same.
assert(Mem:memory u=memory mid)by(exact(eq_trans(eq_sym(f_equal (@memory _ _)SF))(f_equal fst Same))).
assert(Gl:globals u=globals mid)by(exact(eq_trans(eq_sym(f_equal globals SF))(f_equal snd Same))).
unfold writer_cells;rewrite Mem,Gl.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock en=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:Qz1d0.entry_call en(ca_fn second)(ca_args second)p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
destruct(writer_destination en _ _ _ _ ca p l sh (proj1 M) Fill Key Ent)as([(Bad & _)|(_ & [(_ & ->)|(_ & ->)])] & Dest).
- vm_compute in Bad;discriminate Bad.
- exact(create_address_frame (set_locals l(dec_clock en)) z ca stop val M ScratchEn Hp (aligned_heap_next ca _) Floor Room Cap Dest Body).
- exact(create2_address_frame (set_locals l(dec_clock en)) z ca stop val M ScratchEn Hp (aligned_heap_next ca _) Floor Room Cap Dest Body).
Qed.


Theorem allocation_writer_frame (h u prior pre:S) ca second:
mapped h ->Scratch h ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
heap_ptr_at prior ca ->w2n sponge_frontier<=w2n ca ->w2n ca<=w2n heap_limit ->
heap_ptr_at pre(heap_next ca(n2w 24)) /\
(forall q,w2n sponge_frontier<=w2n q ->w2n q+8<=w2n ca ->memory pre q=memory prior q) /\
(forall q,scratchStart<=w2n q ->memory pre q=memory prior q).
Proof.
intros M ScratchH Path Cut Exec Hp Floor Bound.
destruct(ca_origin h u second M Path)as(x & z & key & To & Ptr & Mem & New & Room & Limit & Tail & _ & Visit).
destruct(before_mark_frame _ _ _ _ _ To)as(a & Ea & Fa).
rewrite ca_cut_shape,Cut in Ea;injection Ea as <-.
destruct(before_mark_frame _ _ _ _ _ Path)as(b & Eb & Fb).
change(evaluate(creation_prefix second,h)=(None,b))in Eb;rewrite Exec in Eb;injection Eb as <-.
assert(key=ca)by(exact(heap_fold prior ca key Hp ltac:(unfold heap_ptr_at;rewrite(f_equal globals Fa:globals prior=globals x);exact Ptr))).
subst key.
set(en:=set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z))in *.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Layout:Scratch en).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_body second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h _ en(proj1 M)(proj1 Q)Visit))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h _ en(proj1 M)(proj2 Q)Visit))as B.
unfold keccak_scratch_layout;rewrite A,B;exact ScratchH. }
assert(Key:has_word en(strlit "ca")ca)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(address_tail_frame en u ca second Me Layout New Floor (Room Bound) Limit Key Tail)as(G & Low & High).
split.
- unfold heap_ptr_at;rewrite(f_equal globals Fb:globals pre=globals u),G;exact New.
- rewrite(f_equal memory Fb:memory pre=memory u),(f_equal memory Fa:memory prior=memory x),<-Mem.
split;assumption.
Qed.
End Qz239a.

Module Qz239b.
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

Import Qz1f75 Qz20d3 Qz20c9 Qz20cd Qz20c8 Qz1d9a Qz1f6b Qz12c Qzb Qz2e8 Qz362 Qz13eb Qz1b30 Qzfc2 Qz200 Qz96 Qz1b53 Qzfc5 Qz1b31 Qz483 Qz487 Qz1c31 Qz1c3d Qz1c40 Qz1e Qz13b8 Qzfa Qz1b27 Qzeb Qz1c4a Qz1d0 Qza0 Qza1 Qz1ba7 Qz1b21 Qz1930 Qz1e3 Qzf20 Qzf Qz15 Qz6f Qz11ad Qzee5 Qz1a0 Qzaf.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.


Definition log_range_origin {F}(a z:state 64 F) ev rec tail l (hp:word 64):=
xinv ev rec tail l z /\
(forall b len,relocated_segment z ev b len ->relocated_segment a ev b len) /\
exists top,heap_ptr_at z top /\ vector_origin a z l (w2n hp) top.

Lemma caught_range_origin {F}(a u out:state 64 F) root stack ev rec tail l (hp:word 64) exn:
mapped u ->nested_frames root stack((ev,rec)::tail) ->log_range_origin a u ev rec tail l hp ->
FLOOKUP(locals u)(strlit "err")=Some exn ->evaluate(frame_error_call,u)=(None,out) ->
log_range_origin a out ev rec tail l hp.
Proof.
intros Mu N (Xu & Back & top & Htop & Origin) Er Handler.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(xinv_caught u out root stack ev rec tail l exn Mu N Xu Er Handler)as Xo.
destruct(caught_handler_body u out exn(proj1 Mu)Er Handler)as(err & ls & u' & v & -> & Arg & Body & End).
set(entry':=set_locals ls(dec_clock u))in *.
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
destruct(exception_frame_keys entry' u' ev rec err v(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mu Emu Evu Curu Fe Gap Arg Body)as(Keys & Keep).
pose proof(executing_stack_floor u ev rec(proj1 Xu))as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/w2n ev+280<=w2n x \/x=(ev+n2w 136)%w) ->handler_outside ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
(destruct X as[X|[X|[X|X]]];[rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite !Off in X by lia;lia])|].
intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(MemO:memory out=memory u')by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals u')by exact(f_equal(@globals 64 F)End).
pose proof Xu as(_ & ((tab & keys & nodes & ord & cp & size & stride & P136 & _ & Order & Log & Rb & Lh & _) & _) & _ & L).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
split;[exact Xo|split].
- intros b len Seg;apply Back;apply(relocated_back_five u out ev tab b len P136);[|intros i Ii|exact Seg].
+ rewrite MemO;apply Keep;apply Gen;right;right;right;reflexivity.
+ rewrite MemO;apply Keep;apply Gen;right;left;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- exists top;split.
+ unfold heap_ptr_at;rewrite GO,(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Htop.
+ apply(vector_origin_frame a u out l _ top top Origin (N.le_refl _)).
destruct Log as(l0 & d & n & c & Slot & _ & _ & Upper & _).
rewrite L in Slot;injection Slot as <-. specialize(Lh l L).
intros i Ii;unfold gas_cell;rewrite MemO;apply Keep;apply Gen;right;left.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem log_dispatch_range {F}(start a out:state 64 F) root stack ev rec tail l op gas height bs tx msg fence first hp:
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
(forall en owns,state_frame en=state_frame a ->runtime_tables_owning en bs tx msg fence first owns ->
packet_state en ev rec tail ->frame_log_storage en ev l hp (heap_frozen en hp bs tx msg owns tail)) ->
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_range_origin a out ev rec tail l hp.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>log_range_origin a z ev rec tail l hp).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (X & Back & top & Htop & O).
split;[apply(xinv_data x y root stack ev rec tail l N);[change(memory_globals(state_frame y)=memory_globals x);rewrite SF;reflexivity|exact(f_equal(@memaddrs 64 F)SF)|exact X]|].
split;[intros b len Seg;apply Back;change(relocated_segment(state_frame x)ev b len);rewrite <-SF;exact Seg|].
exists top;change(heap_ptr_at(state_frame y)top /\vector_origin a(state_frame y)l(w2n hp)top);rewrite SF;auto. }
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
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite G;exact H).
pose proof(reserved_chain_mg a en _ _ _ _ _ _ Mem G Dom Be C)as(owns & Ren & Res).
pose proof(log_packet_body start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(log_inv_entry en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(heap_frozen en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init) Body Lf)as((Xz & Bfz & Baz & (Fz & Ff) & Kb & Kt & Dz & Bez & stop & Hst & Ast & Sp) & (_ & _ & _ & _ & _ & top & _ & Origin & d & n & c & Htop & _)).
split;[exact Xz|split].
- intros b len Seg;change(relocated_segment(state_frame a)ev b len);rewrite <-SFa.
destruct Pen as((tab & keys & nodes & ord & cp & size & stride & P136 & _) & _).
destruct(Ff ev rec (or_introl eq_refl) tab P136)as(K136 & Kh).
exact(relocated_back_five en zz ev tab b len P136 K136 Kh Seg).
- exists top;split;[exact Htop|].
change(vector_origin(state_frame a)zz l(w2n hp)top);rewrite <-SFa;exact Origin. }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof(Pcl z u eq_refl (Transfer z _ Run eq_refl))as U.
assert(Mu:mapped u)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
exact(caught_range_origin a u out root stack ev rec tail l hp exn Mu N U Er Handler).
Qed.


Theorem active_log_range {F}(start a out:state 64 F) root stack ev rec tail l op gas height bs tx msg fence first hp:
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
reserved_log a bs tx msg fence first ev ->
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->placed_frame_buffer a ev ->guest_arenas a ->gas_cell a ev 16=Word height ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->
len_aligned a ev ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_range_origin a out ev rec [] l hp.
Proof.
intros C H Hi Res Ms Site Range Fetch M N X Bf Ba H16 G64 Gas Al Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct X as(S & (A & _) & B & L).
assert(X:xinv ev rec [] l a).
{ split;[exact S|split;[|exact(conj B L)]].
split;[exact A|split;[intros p r []|intros tab stride _ _ _ p r b len []]]. }
assert(C0:reserved_chain a bs tx msg fence first[(ev,rec)]).
{ destruct C as(owns & Rt & Keep);exists owns;split;[exact Rt|].
intros p r [I|[]];exact(Keep p r (or_introl I)). }
refine(log_dispatch_range start a out rec [] ev rec [] l op gas height bs tx msg fence first hp
C0 H Hi _ Ms Site Range Fetch M (single_frame ev rec Fe Gap) X Bf Ba H16 G64 Gas Al Call).
intros en owns Eq Rt Pen.
refine(reserved_frozen_log en ev rec [] l bs tx msg fence first hp owns Pen _
(reserved_log_transfer a en _ _ _ _ _ _ Eq Res) _ Rt _ Hi).
- change(gas_cell(state_frame en)ev 88=panSem.Word l);rewrite Eq;exact L.
- intros l0 d c _ _ _ _ _ p r b len [].
- change(heap_ptr_at(state_frame en)hp);rewrite Eq;exact H.
Qed.
End Qz239b.

Module Qz239c.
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

Import Qz239b Qz20c8 Qz1f6b Qz1a70 Qz1210 Qzf20 Qz1a68 Qz1b30 Qz12c Qz1a0 Qz819 Qza12.
Open Scope N_scope.
Import ListNotations.

(* Both layouts use the same rows. Thus even if the second heap is larger,
   every table segment ends before the new allocation starts. *)
Lemma reserve_after_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data len:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->
w2n hp<=w2n data ->24<=len ->w2n data+len<=w2n stop ->
w2n msg+176<=w2n data /\exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns data len.
Proof.
intros(_ & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & _ & G & _)
(Pt & Al & Lim & B & T & Fm & M & H & Bs & Ts & Bl & Tr & Wa & (Ready & Peer) & Nd & _) Low Size End.
split;[lia|].
exists(fun b k=>b=data /\k=len);split;[|auto].
exists stop,old,fresh,warm;do 13(split;[assumption|]).
split.
- split;[|exact Peer]. intros r I;split;[exact(proj1(Ready r I))|].
intros b k c m (-> & ->) Seg;right.
pose proof(ready_segments_below s hp r c m (proj1(proj1 G r I)) Seg);lia.
- split;[exact Nd|]. intros b k (-> & ->);lia.
Qed.

Lemma reserve_log_range {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm ev rec l:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->
preserves_reservations s t bs tx msg fence first ->
gas_cell s ev 88=panSem.Word l ->reserved_log s bs tx msg fence first ev ->
log_range_origin s t ev rec [] l hp ->
gas_cell s l 16<>panSem.Word(n2w 1) ->
reserved_log t bs tx msg fence first ev.
Proof.
intros Before After Keep L Res ((_ & _ & _ & Slot) & _ & top & Ptr & O) Big l0 data c L0 D C Small Low.
rewrite Slot in L0;injection L0 as <-.
destruct(O data c D C Small)as[(D0 & C0)|(Floor & Span & _ & [Size|Tiny])];[| |contradiction].
- destruct(Res l data c L D0 C0 Small Low)as(A & owns & Rt & R).
split;[exact A|exists owns;exact(conj(Keep owns Rt)R)].
- pose proof(proj1 After)as H. unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exact(reserve_after_layout s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data (8*c)
Before After Floor ltac:(lia) Span).
Qed.

Import Qz1f6e Qz1b21.

Lemma log_packet_origin {F}(s t:state 64 F)ev rec l hp:
gas_cell s ev 88=panSem.Word l ->log_range_origin s t ev rec [] l hp ->
forall b len,packet_allocations t ev b len ->
packet_allocations s ev b len \/w2n hp<=w2n b.
Proof.
intros L ((_ & _ & _ & Slot) & Back & top & _ & O) b len [Del|(l0 & c & S & D & C & Small & Low & E)].
- left;left;exact(Back b len Del).
- rewrite Slot in S;injection S as <-.
destruct(O b c D C Small)as[(D0 & C0)|(Floor & _)];[|now right].
left;right;exists l,c;auto 8.
Qed.

Lemma log_packet_apart {F}(s t:state 64 F)ev rec l hp r:
gas_cell s ev 88=panSem.Word l ->log_range_origin s t ev rec [] l hp ->
(forall c k,instance_segments r c k ->w2n c+k<=w2n hp) ->
apart_from(packet_allocations s ev)r ->apart_from(packet_allocations t ev)r.
Proof.
intros L Range Below Old b len c k P Seg.
destruct(log_packet_origin s t ev rec l hp L Range b len P)as[Prev|Low].
- exact(Old b len c k Prev Seg).
- right;specialize(Below c k Seg);lia.
Qed.
End Qz239c.

Module Qz239d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz233f Qz2378 Qz239a Qz239c Qz237a Qz186a Qz170b Qz45e Qz428 Qz1cc6 Qz1d1 Qz1ce7 Qz1212 Qz1210 Qz1e Qzfa Qz11e9 Qzf20 Qzf Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import alignment.



Theorem reserve_address (h u prior pre:S) ca second bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Scratch h ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
heap_ptr_at prior ca ->w2n ca+24<=w2n(heap_next ca(n2w 24)) ->
w2n sponge_frontier<=w2n bs ->
lookup_handles prior bs pl rows n bo arr tx log builder msg fence first ->
lookup_handles pre bs pl rows n bo arr tx log builder msg fence first ->
exists owns,runtime_tables_owning pre bs tx msg fence first owns /\owns ca 24.
Proof.
intros M ScratchH Path Cut Exec Hp Room Floor Ix Now.
destruct(lookup_layout_exists prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L & _).
pose proof(heap_fold prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_ & Al & Limit & BT & Th & Fm & Msg & Top & FH & _).
destruct(allocation_writer_frame h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia) Limit)as(New & Low & High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' & _ & B' & _).
pose proof Now as(((endp & os & fs & ws & Pend & _ & Cap & _ & _ & _ & _ & _ & Bs & Ts & _) & _) & _).
pose proof(heap_fold pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a (N.le_trans _ _ _ Floor(lookup_layout_above_block prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(lookup_layout_below prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(runtime_lookup_layout_frame prior pre bs pl rows n bo arr tx log builder msg fence first ca
(heap_next ca(n2w 24)) old fresh warm L New (aligned_heap_next ca _) ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B)) Keep)as After.
exact(proj2(reserve_after_layout prior pre bs pl rows n bo arr tx log builder msg fence first ca
(heap_next ca(n2w 24)) old fresh warm ca 24 L After (N.le_refl _) (N.le_refl _) Room)).
Qed.
End Qz239d.

Module Qz239e.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qz1a0 Qzf14 Qzf33 Qz170b Qzf11 Qzf1f Qzd81 Qzf98 Qz55a Qz769 Qza12 Qz96 Qzd9f Qz12c Qza0f.
Open Scope N_scope.

(* The warmed table predates the address.  Only the order and capacity
   cells are needed to carry that fact across the sender lookup. *)
Definition before_address {F}(s:state 64 F) tab ca :=
key_above_table (load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80)) ca.

Lemma allocation_above_warm {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev a b ca:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
heap_ptr_at s ca ->before_address s (load_table(memory s)ev 168) ca.
Proof.
intros(Tables & (floor & Rows) & A & B) Hp.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)
as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
pose proof(heap_fold s ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
rewrite <-Pa;unfold before_address,key_above_table,load_table.
unfold gas_cell in Order,Cap;rewrite Order,Cap;cbn[theWord].
rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt ca);lia);exact End.
Qed.

Lemma warm_key_from_allocation {F}(s t:state 64 F)tab ca hp:
before_address s tab ca ->
(forall i,i=48 \/i=80 ->gas_cell t tab i=gas_cell s tab i) ->
aligned 3 ca ->heap_ptr_at t hp ->w2n ca+20<=w2n hp ->
warm_relative_key t tab ca.
Proof.
intros Above Keep Align H Room.
exists hp;split;[exact H|left;right;split;[|auto]].
unfold before_address,load_table in *;unfold gas_cell in Keep.
rewrite(Keep 48(or_introl eq_refl)),(Keep 80(or_intror eq_refl));exact Above.
Qed.
End Qz239e.

Module Qz239f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz505 Qz2399 Qz2398 Qz237c Qz2379 Qz233f Qz2378 Qz237f Qz237a Qz185a Qz257 Qzb Qz18d8 Qz186a Qz170b Qz45e Qz24e Qz428 Qz1cc6 Qz1d1 Qz1e Qzfa Qz2ef Qz1d0 Qz45d Qzf Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import Qz239a Qz239e Qzf33 Qzf14 Qz136 Qzdff Qz769 Qz96 Qz12c Qzf98 Qza12.
Import alignment.

Theorem creation_key_ready (h u prior pre:S) ca second bs pl rows n bo arr tx log builder msg fence first ev a b:
mapped h ->Scratch h ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
heap_ptr_at prior ca ->w2n ca+24<=w2n(heap_next ca(n2w 24)) ->frame_record ev ->w2n sponge_frontier<=w2n bs ->
linked_driver_memory prior bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs<=w2n(load_table(memory prior)msg 152) ->
heap_ptr_at pre(heap_next ca(n2w 24)) /\
warm_relative_key pre(load_table(memory pre)ev 168)ca.
Proof.
intros M Layout Path Cut Exec Hp Room Fr Floor Link Handle.
pose proof(allocation_above_warm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Hp)as Above.
destruct Link as(Tables & (floor & Rows) & A & B).
destruct(rebase_child_rows prior bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)
as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
pose proof(heap_fold prior ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments prior ca _ _ _ _ Contents Base Wide _ _ (or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
rewrite <-A,<-Pa in Handle.
destruct(allocation_writer_frame h u prior pre ca second M Layout Path Cut Exec Hp ltac:(lia) Limit)as(New & Low & High).
assert(Eq:load_table(memory pre)ev 168=load_table(memory prior)ev 168).
{ unfold load_table;rewrite High;[reflexivity|].
destruct Fr as(L & R & _);change(w2n ev+280<=2965299200)in R.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Eq;split;[exact New|].
refine(warm_key_from_allocation prior pre _ ca _ Above _ Al New _).
- intros i J;unfold gas_cell;rewrite <-Pa;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt ca);lia);lia.
- lia.
Qed.
End Qz239f.

Module Qz23a0.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import extra.
Import alist.
Import Qz1c4 Qz122c Qze08.
Theorem clear_at_call_capacity {F}(s t:state 64 F) ev empty:
code s=guest_table ->has_word s(strlit "empty")empty ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(clear_at_call,s)=(None,t) ->
gas_cell t ev 216=Word(n2w 0).
Proof.
intros Code Local Ev Empty E.
destruct(source_work_total statement_steps clear_at_call s) as(k & W).
destruct(discard_returned_grade s t _ _ k E W) as(vs & p & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Local in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct (_ && _)%bool eqn:Valid in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(empty_retdata_capacity_body entry z ev rv) end;try assumption.
unfold has_word;cbn [set_locals locals];vm_compute;reflexivity.
Qed.
End Qz23a0.

Module Qz23a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2342 Qz2345 Qz2341 Qz12c Qz1c44 Qzb Qz1cc8 Qz18d8 Qz2d0 Qzd9f Qz1d1 Qzfa Qzf Qzfdb Qz23a0.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Import lemmas.

Lemma creation_sender_zero (en x:S) ev:
code en=guest_table ->active_child en ev ->empty_word en ->
caller_path account_mark sender_site x gc_body en ->
gas_cell x ev 216=panSem.Word(n2w 0).
Proof.
intros C Ev (w & Empty) Path.
rewrite sender_shape in Path.
destruct(Qz18d8.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qz18d8.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(caller_path_dec _ _ _ _ _ _ _ _ P3 eq_refl)as(m & Read & P4).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P4 eq_refl)as(v & ReadAddr & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
change(FLOOKUP(globals en)(strlit "evm_empty")=Some empty)in Emp.
rewrite Empty in Emp;injection Emp as <-.
refine(clear_at_call_capacity (set_var(strlit "empty")(ValWord w)(set_var(strlit "call_data")cd en))
y ev w C _ Ev Empty Clear).
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz23a1.

Module Qz23a2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz2328 Qz231f Qz21e3 Qz1f6b Qz1a70 Qzf1f Qz12c Qz3c6 Qz122e Qz1b20 Qz13b8 Qz136 Qz96 Qzf76 Qz769 Qz36a Qz352 Qz1b1f.
Import Qz2329 Qz232e Qz2330 Qz1f5e Qz2233 Qz233d Qz2e6 Qz13e7 Qz13e1 Qzd9f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* A new child takes scratch below the old continuation. The parent
   changes its output bookkeeping but retains its log and message. *)
Definition upper_switch (s t:S) ev (top:word 64):Prop:=
above_active_frame s t ev /\record_words s t top /\
(forall l,gas_cell s ev 88=panSem.Word l ->
forall i,i=0 \/i=16 ->gas_cell t l i=gas_cell s l i) /\
forall i,List.In i [88;112;168;176] ->gas_cell t ev i=gas_cell s ev i.

Lemma switch_log (s t:S) ev top bs tx msg fence first:
upper_switch s t ev top ->frame_record ev ->full_packet s ev top ->
preserves_reservations s t bs tx msg fence first ->
reserved_log s bs tx msg fence first ev ->reserved_log t bs tx msg fence first ev.
Proof.
intros (_ & _ & Keep & Slots) (_ & Roof & _) (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Pres R.
intros l' a c Slot Ptr Cap Small Low.
rewrite(Slots 88 (or_introl eq_refl)),L in Slot;injection Slot as <-.
rewrite (Keep l L) in Ptr,Cap by auto.
destruct(R l a c L Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.

Lemma switch_saved (s t:S) ev top tail root stack child next bs tx msg fence first:
current_chain s ev top tail ->current_chain t child next ((ev,top)::tail) ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
upper_switch s t ev top ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
parent_ready t bs tx msg fence first ev next ->target_location t ev msg bs ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
Proof.
intros Cs (At & Bt & Ct) N Full (Hi & Keep & _ & Slots) Pres Msg Ready Loc Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(chain_determined t child next _ Ct _ Ch)as Eq;injection Eq as <-.
destruct Edge as[New|Edge];[injection New as <- <-;exact(conj Ready Loc)|].
destruct(nested_frame_geometry _ _ _ N)as(((_ & Top & _) & Space & _) & _).
change scratchEnd with 2965299200 in Top.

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
refine(holds_local _ _ _ _ Out).
intros a [(i & Off & ->)|(i & Off & ->)].
* apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
* destruct Pos as[->|Up];[apply Keep;cbn in Off;lia|].
apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.

Theorem switch_launcher (s t:S) ev top tail root stack child next bs tx msg fence first:
current_chain s ev top tail ->current_chain t child next ((ev,top)::tail) ->
nested_frames root stack ((ev,top)::tail) ->tail_full s tail ->
child_message_links s ev msg ->full_packet s ev top ->reserved_log s bs tx msg fence first ev ->
upper_switch s t ev top ->preserves_reservations s t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell s msg i) ->
(remaining_links s tx ->remaining_links t tx) ->
holds(suspended_output ev next)(memory t) ->target_location t child msg bs ->
(gas_cell t next 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t next 40) ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag (Loc & Marks & Saved & Creation).
pose proof Up as(Hi & Keep & _ & Slots).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Obs:observed_equal s t ev top).
{ intros a ([(i & Small & ->)|High] & _);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj (Mark Marks)(conj
(switch_saved s t ev top tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved)
(creation_push s t ev top tail root stack child next C N Ct Obs (Slots 112 ltac:(cbn;tauto)) Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold active_child in E,A;rewrite A in E;injection E as <-;exact Target.
- refine(conj _(conj Out(switch_log s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold child_message_links,load_table in Links |- *;unfold gas_cell in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans (Slots 112 ltac:(cbn;tauto)) Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.
End Qz23a2.

Module Qz23a3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qzf76 Qz23a2 Qz12c Qz96 Qz136 Qz1b20.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition log_between (s:S) (ev rec:word 64):Prop:=
forall l,gas_cell s ev 88=panSem.Word l ->w2n rec<=w2n l /\w2n l+24<=w2n ev.

Lemma log_between_switch (s t:S) ev rec:
upper_switch s t ev rec ->log_between s ev rec ->log_between t ev rec.
Proof.
intros (_ & _ & _ & Slots) Log l P;rewrite (Slots 88(or_introl eq_refl)) in P;exact(Log l P).
Qed.

Lemma log_between_packet (s:S) ev rec:full_packet s ev rec ->log_between s ev rec.
Proof.
intros (tab & k & n & o & cap & size & stride & _ & _ & (A & B & C & D & E) &
(p & data & count & mx & L & _ & _ & Room & _) & Lower & Above & _) l P.
pose proof(Above l P);rewrite L in P;injection P as <-;lia.
Qed.

(* The child message is below sp. Only output fields of the parent
   can be overwritten above sp during its allocation. *)
Lemma message_upper (s t:S) ev rec (sp:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->w2n sp<=w2n rec ->
log_between s ev rec ->
(forall a,w2n sp<=w2n a ->(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->
memory t a=memory s a) ->
upper_switch s t ev rec.
Proof.
intros (_ & Roof & _) Gap Below Log Keep.
change(w2n ev+280<=2965299200)in Roof.
assert(Low:forall (p:word 64) i,w2n rec<=w2n p ->w2n p+i<w2n ev ->gas_cell t p i=gas_cell s p i).
{ intros p i A B;unfold gas_cell;apply Keep.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off I E;apply(f_equal (@w2n 64))in E.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia. }
repeat split.
- intros a H;apply Keep;[lia|intros off I;apply above_field_disjoint;[exact H|cbn in I;lia]].
- intros i I;apply Low;lia.
- intros l P i I;destruct(Log l P);apply Low;lia.
- intros i I;unfold gas_cell;apply Keep.
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ intros off J Eq;apply(f_equal (@w2n 64))in Eq;cbn in I,J.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz23a3.

Module Qz23a4.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz273 Qz251 Qz253 Qz252 Qz275 Qz206 Qz203 Qz200 Qz274 Qz207 Qz1e Qz6f Qzeb Qzd Qzc4 Qzfa Qz165 Qzb Qza0 Qz24e Qz1d1.
Open Scope N_scope.

Import Qz276 Qz27a Qz166 Qzf Qz1d0 Qz137 Qz278 Qz279.
Import Qz277 Qz27b Qz24e Qzfc Qz144 Qz127 Qz116 Qzec.
Import panLang.
Import panProps.
Import extra.
Import Qzd9 Qzc7 Qz136 Qz1db Qz209.
Local Opaque evaluate source_work guest_table.
Import Qz27c Qz1e3 Qz2d0 Qz2ef Qz769 Qz311 Qz377.
Import Qz23a0 Qz982 Qz37f Qza1 Qz99 Qz250 Qzb0 Qz6f Qz136 Qzda3 Qzd9f.
Definition after_child_scratch:=match snd depth_parts with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition call_data_exp:=match snd depth_parts with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example capture_child_scratch:snd depth_parts=Dec(strlit "call_data")One call_data_exp(DecCall(strlit "child_mark")One(strlit "scratch_mark")[]after_child_scratch).
Proof. reflexivity. Qed.
End Qz23a4.

Module Qz23a5.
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
Import Qz2e3 Qzdaa Qz12c Qz1c44 Qz972 Qzb Qz277 Qz186a Qz136 Qzc4 Qze08 Qz23a4 Qz8e Qz1d1 Qz1ba Qz1d0 Qza0 Qza1 Qz1db Qzf Qz99 Qz982 Qz27c Qzc7 Qz332 Qz23a0.
Open Scope N_scope.
Lemma cleared_generic_slots {F}(s t:state 64 F) ev empty keys:
(forall key,List.In key keys ->framed key clear_at_call=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u last,reached begin_generic s (snd depth_parts) u /\
evaluate(snd depth_parts,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
same_slots keys s u /\ state_frame t=state_frame last /\ globals u=globals s /\gas_cell u ev 216=panSem.Word(n2w 0) /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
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
destruct(Qz1ba.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(panSem.Return(ValWord(n2w 1))),last)) in Tail.
rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u)) as[[r|] mid] eqn:Guard.
{ injection Tail as -> ->;discriminate(depth_test_returns_zero _ _ _ Guard). }
destruct(success_depth_test _ _ Guard) as(-> & _).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D (seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member) as(Fk & Kmsg & Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(framed_sound key clear_at_call Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G(conj (clear_at_call_capacity x y ev empty Code Local Ev Empty Clear) Foot))].
Qed.

Theorem output_binding_slots {F}(s t:state 64 F) ev empty keys:
prefix_target child_msg_mark keys (snd depth_parts)=Some child_msg_site ->
(forall key,List.In key keys ->framed key clear_at_call=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots keys s v /\globals v=globals s /\
gas_cell v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(cleared_generic_slots s t ev empty keys Keys C E Empty Run)as(u & z & At & Tail & Slots & Outer & G & Zero & Foot).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ At Tail)as(v & last & Path & Here & Args & Bind).
destruct(before_mark_state _ _ _ _ _ Path) as(w & Prefix & Data).
assert(Cu:code u=guest_table)by(rewrite(reached_code _ _ _ _ At);exact C).
pose proof(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Exit).
rewrite Tail in Back;injection Back as <-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold gas_cell;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp Sp.
rewrite capture_child_scratch in Path.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(arg & _ & Next).
destruct(path_binding_result child_msg_mark _ _ _ (strlit "child_mark") One (strlit "scratch_mark") [] after_child_scratch eq_refl Next)as(pc & ls & rt & val & mid & (vs & A & L & _) & B & Rest).
injection A as <-.
set(st:=set_var(strlit "call_data")arg u)in *.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))
by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))
by(unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(mark_binding_return _ _ _ _ _ _ _ _ _ Fn Hs L B)as(_ & _ & ->).
assert(Test:spine_keeps(strlit "child_mark")child_msg_mark after_child_scratch=true)by(vm_compute;reflexivity).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest Test);apply lk_same.
Qed.
End Qz23a5.

Module Qz23a6.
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
Import Qz21d7 Qz23a5 Qze09 Qze07 Qze05 Qz12c Qz2ce Qzf6e Qzb Qz96 Qze08 Qzf6b Qz1d1 Qz34d Qzb0 Qz27b Qz36b Qzf69 Qzee1 Qz1d0 Qza0 Qz1db Qzf Qz982 Qz209 Qz250 Qze06 Qzb4.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.


Definition saved_keys:=strlit "out_start"::strlit "caller"::strlit "to"::child_argument_keys.
Theorem saved_binding {F}(s t:state 64 F) ev empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s Qze08.child_msg_site v /\
evaluate(Qze08.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots saved_keys s v /\globals v=globals s /\
gas_cell v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply output_binding_slots;[reflexivity|].
intros key [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem saved_transfer_launch {F}(s t:state 64 F) ev rec tail empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->separated_records ev rec tail ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
gas_cell site ev 216=panSem.Word(n2w 0) /\has_word site(strlit "child_mark")sp /\
same_slots [strlit "out_start";strlit "out_size"] s site /\
gas_cell site ev 32=gas_cell s ev 32 /\
state_frame t=state_frame last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(quiet_generic_arguments s ->quiet_transfer site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(saved_binding s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Zero & Mark & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qze08.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body) as Shape.
destruct(rv) as[[m]| |];try discriminate Shape.
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body) as Launch.
assert(Cv:code v=guest_table) by(rewrite(reached_code _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(child_entry_arguments(dec_clock v) vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(child_message_inherits_access (set_locals ls(dec_clock v)) endc ev fp sp gas bank (ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia) Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(child_message_globals (set_locals ls(dec_clock v)) endc fp sp (ValWord m) Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->gas_cell v ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Frame;intros i In Eq;apply Qzb4.offset_equal in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(constructed_child_message_footprint (set_locals ls(dec_clock v)) endc fp sp gas bank (ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(reached_domain _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A (Old 168 (or_introl eq_refl)))|split;[exact(eq_trans B (Old 176 (or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(gas_cell endc ev 216=panSem.Word(n2w 0));unfold gas_cell;rewrite Far by lia;exact Zero|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Mark;now rewrite <-G|].
split.
{ intros key [<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold saved_keys,child_argument_keys;cbn;auto 10. }
split.
{ change(gas_cell endc ev 32=gas_cell s ev 32);unfold gas_cell;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(generic_child_addresses v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold has_word;rewrite Slots by (unfold saved_keys;cbn;auto);assumption. }
intro Q;change(quiet_transfer endc m);eapply constructed_generic_quiet;[exact Cv|exact(quiet_arguments_at_binding s v Q (fun k I=>Slots k (or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a [LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite frame_slot_offset in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qz23a6.

Module Qz23a7.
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
Import Qz21d7 Qz23a3 Qz23a2 Qz12c Qz2ce Qzb Qz13e3 Qz136 Qz27b Qz36b Qzf69 Qzee1 Qz1d0 Qza0 Qzf Qz982 Qzaf.
Import Qz23a6 Qz1d1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition message_site_mode (quiet:bool) (s t:S) ev rec:Prop:=
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
state_frame t=state_frame last /\upper_switch s site ev rec /\
(forall a,w2n a<scratchStart ->memory site a=memory s a) /\
(if quiet then quiet_transfer site m else True) /\transfer_arguments s site m /\
gas_cell site ev 216=panSem.Word(n2w 0) /\has_word site(strlit "child_mark")sp /\
same_slots [strlit "out_start";strlit "out_size"] s site /\gas_cell site ev 32=gas_cell s ev 32.

Lemma reached_message_site_mode (quiet:bool) (s t:S) ev rec:
code s=guest_table ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->(if quiet then quiet_generic_arguments s else True) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
message_site_mode quiet s t ev rec.
Proof.
intros C (hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Fit & _) Fr Gap
((Ev & _ & (empty & Empty) & _) & (base & cap & top & _ & _ & T & B & _) & _) Log Quiet Run.
rewrite Sp in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr(conj Gap _));intros f I;inversion I).
destruct(saved_transfer_launch s t ev rec [] empty C Ev Empty Ar Geo Run)
as(site & last & m & fp' & sp' & R & Launch & Cm & Valid & Sp' & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
assert(Q:if quiet then quiet_transfer site m else True)by(destruct quiet;[exact(Qt Quiet)|exact Logic.I]).
exists site,last,m,fp,sp.
refine(conj R(conj Launch(conj Cm(conj Valid(conj Sp(conj Fp(conj Low(conj High(conj B
(conj G(conj Addr(conj Stor(conj Outer(conj _ (conj _ (conj Q (conj Args(conj Zero(conj Mark(conj Keys Len)))))))))))))))))))).
- apply(message_upper s site ev rec sp Fr Gap B Log);intros a H Ne;apply Older;auto.
- intros a H;apply Older;left;lia.
Qed.

Definition message_site:=message_site_mode true.
Definition reached_message_site:=reached_message_site_mode true.
End Qz23a7.

Module Qz23a8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz2275 Qz2389 Qz2388 Qz238f Qz238a Qz226a Qzfa9 Qzd77 Qzd Qz157f Qz13e3 Qz45e Qz136 Qz11e8 Qz26 Qz11d5 Qzf57 Qz1e Qze13 Qz11e9 Qz2ef Qz7ca Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz279 Qz1e3 Qzf Qz15 Qzf85 Qz2092 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Quiet.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition priced_sites (h:S) f0 ev:Prop:=
forall site x,reached(started_prefix(function_body f0))h site x ->price_leaf site=true ->
~missing_key ev bs pl rows n bo arr tx log builder msg fence first site x.

Lemma quiet_priced_sites input ctxt s0 k sys h f0 ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->guest_arenas s ->frame_record ev ->executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
priced_sites h f0 ev.
Proof.
intros D start main Sys Hit U P Time Floor Order Kind E Arena Fr Live Root Ix site x At Mark.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Sys Hit))as Mh.
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (price_route opcode Op)
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live Root)Ix)). }
destruct(setup_price_reached opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x (launch_fn opcode) started_mark (masked_operand_name opcode) (lookup_tail opcode) site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
Hit U P Time Floor Order
(conj(proj1(proj2(binding_checks opcode Op)))(ex_intro _ _ (handler_code_binding opcode Op))) Mh Fr Js Orig Price Tail Mark).
Qed.

(* These two opcodes have no insufficient-funds branch, so the funds
   marker used by paid_lookup leaves their entire handler intact. *)
Lemma quiet_lookup_safe h f0 ev:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
forall u a site args x p ls rt val z,
frame_record ev ->w2n u+104<=w2n ev ->Qz21e0.copy_clear ev u a ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev u a x ->
Qz1d0.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev u a z.
Proof.
intros Kind Safe u a site args x p ls rt val z Fr Gap Cl Here At.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ (reached_root _ _) At Here)as(q & R & H).
refine(Safe u a q args x p ls rt val z Fr Gap Cl H _).
destruct Kind as[->| ->];exact R.
Qed.
End Quiet.
End Qz23a8.

Module Qz23a9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz225c Qz2331 Qz21e3 Qz2275 Qz2349 Qz21dc Qz226c Qz2388 Qz2270 Qz23a8 Qz21e1 Qz225a Qz225b Qz226a Qz21e2 Qz2255 Qz1f5d Qz2269 Qzd77 Qz12c Qzd Qz157f Qzfa6 Qzfa2 Qz13e3 Qz136 Qz2da Qzfc5 Qzd6c Qz487 Qz1f40 Qzf33 Qzf57 Qz1e Qz959 Qz2ef Qz30f Qz1d0 Qza0 Qza1 Qz279 Qzf Qz15 Qzf85 Qz1e2 Qz2092 Qz2090 Qzaf Qzb4.
Import Qz233d Qz234a Qz11e9.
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

Lemma quiet_tables start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz15.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz1d0.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive) Init Safe Price Lookup Seed.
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

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (I0 & Rx) Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz1d0.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec).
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
split;[|exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High))].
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
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp).
exact(conj Ly(record_trans s x y rec Rx Kp)).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz(record_trans s x z rec Rx Kp)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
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
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz23a9.

Module Qz23aa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz1d8c Qz1d93 Qz1d92 Qz1d8d Qz11be Qzd77 Qze14 Qz12c Qzd Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz1ccf Qz953 Qzfc5 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qze13 Qz13b8 Qzeeb Qz2ef Qz7ca Qz1d0 Qz1170 Qza1 Qz1e3 Qzf Qz1d85 Qz15 Qz11ad Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_buffer input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz15.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Buf.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & _ & Done)|(u1 & l1 & _ & S1 & M1 & B1 & _ & Keep1 & _ & R1 & F1)];[exact(Done Buf)|apply(buffer_data_transfer l1 t ev(f_equal (@memory_globals _)F1))].
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & _ & Keep2 & A2 & _ & R2 & F2);apply(buffer_data_transfer l2 l1 ev(f_equal (@memory_globals _)F2)).
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & _ & Done)|(u3 & l3 & c & S3 & M3 & B3 & _ & Keep3 & Loc3 & R3 & F3)];[exact(Done(Keep2(Keep1 Buf)))|apply(buffer_data_transfer l3 l2 ev(f_equal (@memory_globals _)F3))].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
assert(Buf3:placed_frame_buffer u3 ev)by exact(Keep3(Keep2(Keep1 Buf))).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(proj2(buffered_phrase chg u3 l3 ev rec 2 _ Cc M3 Fr (conj(proj1 LF3)Buf3) E Lf)). }
pose proof(proj2(buffered_phrase chg u3 u4 ev rec 2 _ Cc M3 Fr (conj(proj1 LF3)Buf3) E Logic.I))as Buf4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz15.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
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
apply(buffer_data_transfer last l3 ev(f_equal (@memory_globals _)Ft)).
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
assert(BufZ:buffered_stack z ev rec).
{ assert(BufE:placed_frame_buffer en ev)by exact(Keep5 Buf4).
destruct ext.
- destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(_ & Keep & _ & _ & _ & _ & (S & _) & _).
exact(conj S(Keep BufE)).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qz1e3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|apply(buffer_fields_transfer en z ev)].
+ exact(get_account_frame_keys en z _ (proj1 M5) Body _ (or_intror(or_intror(or_intror eq_refl)))).
+ intros i I;unfold gas_cell;unfold buffer_offset in I.
pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
refine(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1e3.reached_trans _ _ _ _ _ _ Root In) (proj1(proj2(proj1(proj2(proj2 Ben))))) _ Kp Kaddr Spen _ _ U P Body _).
all:try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
+ exact BufE. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(proj2(buffered_phrase T u6 last ev rec 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr BufZ Tail Lf)).
Qed.
End Qz23aa.

Module Qz23ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz23aa Qz1d93 Qz2083 Qz20e2 Qz20da Qzd Qz1d91 Qz45e Qz200 Qzfc5 Qz26 Qz1cb5 Qzf33 Qz1e Qze13 Qz13b8 Qzfa Qz11e9 Qz2ef Qz7ca Qz1d0 Qza14 Qza0 Qz1e3 Qzf Qz1ced Qz15.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Theorem account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
placed_frame_buffer s ev ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev) /\
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
split.
2:{ exact(account_dispatch_reads input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(simple_packet_dispatch main sys s t root stack ev rec tail l op bs tx msg fence first Byte At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[exact Jy|].
destruct Kind as[->|[->| ->]].
- exact(account_tail_buffer input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Bh).
- exact(account_tail_buffer input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Bh).
- exact(account_tail_buffer input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Bh).
Qed.
End Qz23ab.

Module Qz23ac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz21dd Qz1d92 Qz22e1 Qzd Qzb Qz45e Qz96 Qzd6c Qze13 Qz13b8 Qz7ca Qzf0e Qz1d0 Qza14 Qzf Qz15 Qza01 Qzaf Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Theorem size_read_regions input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
startup_stack z ev rec /\preserves_regions en z bs tx msg fence first.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(ext_code_regions input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys Site U P (N.le_trans _ _ _ Time Ck) Sponge Gap After (proj1(proj1(proj1(proj2 B)))) R Cache Idx Order Key Hi Fit Run).
Qed.
End Qz23ac.

Module Qz23ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d87 Qz21dd Qz21df Qz21aa Qz1d93 Qz1f0f Qz20da Qz23ac Qz21a8 Qz1d89 Qzd Qz1d91 Qz45e Qz1a9c Qz200 Qz26 Qzd6c Qz1cb5 Qzf33 Qz1e Qze13 Qz13b8 Qzfa Qz11e9 Qz1ac2 Qz2ef Qz7ca Qz1d0 Qza14 Qz1e3 Qzf Qz1ced Qz15 Qza01 Qz1a0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Lemma region_return {F}(s x y:state 64 F)bs tx msg fence first:
dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
preserves_regions s x bs tx msg fence first ->preserves_regions s y bs tx msg fence first.
Proof.
intros[Eq|(_ & D & B & K & _)] W H;[exact(regions_frame s x y _ _ _ _ _ Eq H)|].
refine(regions_compose s x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp & _ & _ & _ & P & A & Max & _).
refine(owning_heap_frame x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold heap_ptr_at;rewrite K by(apply in_or_app;left;cbn;tauto);exact P|exact A|exact(conj(N.le_refl _)Max)|
apply K;apply in_or_app;left;cbn;tauto|apply K;apply in_or_app;left;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.

Theorem account_dispatch_regions input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(proj1(proj2(placed_rows_dispatch (fun y=>preserves_regions s y bs tx msg fence first)
(fun x y=>region_return s x y bs tx msg fence first) main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split.
2:{ split;[|exact(proj1 Ly)].
assert(Zero:preserves_regions s s bs tx msg fence first)by(intros owns R0;exists owns;auto).
refine(regions_compose s h y _ _ _ _ _ (regions_frame s s h _ _ _ _ _ Eq Zero) _).
destruct Kind as[->|[->| ->]].
- exact(account_tail_regions input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty ltac:(discriminate)).
- exact(account_tail_regions input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty ltac:(discriminate)).
- refine(account_tail_regions input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty _).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Pre.
destruct(size_read_regions input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak'
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After)as(Stz & W).
exact(conj Stz(regions_compose h en z _ _ _ _ _ Pre W)). }
destruct Kind as[->|[->| ->]].
- exact(account_tail_rows input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- exact(account_tail_rows input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- refine(account_tail_rows input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_rows input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End Qz23ad.

Module Qz23ae.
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
Import Qzeec Qz505 Qz2332 Qz12c Qz2e8 Qz362 Qz13e3 Qz13e0 Qz200 Qz96 Qz136 Qzf43 Qzc4 Qz483 Qz1bf0 Qzf45 Qz1414 Qz1c07 Qz487 Qz1e Qzfa Qzeeb Qz4c7 Qz2ef Qzeb Qz1d0 Qz489 Qza1 Qzf Qzf41 Qz6f Qzee5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition saved_word {F}(x:state 64 F) ev rec a v:=
executing_stack_words x ev rec /\memory x a=v.
Lemma saved_word_data {F}(x y:state 64 F)ev rec a v:
memory_globals y=memory_globals x ->saved_word x ev rec a v ->saved_word y ev rec a v.
Proof.
intros Eq(W & Old);split;[exact(executing_stack_data x y ev rec Eq W)|now rewrite(f_equal fst Eq:memory y=memory x)].
Qed.

Theorem saved_jump_body {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->
saved_word s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->saved_word t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>saved_word x ev rec a v).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(saved_word_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Old);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(bounded_store_effect _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fields:forall i,8<=i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|].
rewrite(store_word_other x y _ _ _ res A Width E a Out);exact Old.
+ intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct L as(W & Keep).
split;[exact(executing_stack_phrase q x y ev rec 2 res Old Mx Fr (proj1 W)(proj1(proj2 W))(proj2(proj2 W)) E Good)|].
exact(eq_trans(saved_phrase_cells q x y ev rec 2 res Old Mx Fr Gap W E Good a Cls)Keep).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(saved_word_data x z ev rec a v Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(saved_writer_cell(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

(* A classified cell outside the pc word and the handler fields is kept across a jump dispatch (normal or caught). *)
Theorem saved_jump_cell {F} conditional(s t:state 64 F)ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->handler_outside ev rec a ->
saved_word s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->saved_word z ev rec a(memory s a)).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>saved_word x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>saved_word_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(saved_jump_body conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
End Qz23ae.

Module Qz23af.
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
Import Qzeec Qz23ae Qz2332 Qz1c04 Qzf46 Qz1bff Qze14 Qzd Qz166 Qz2e8 Qz362 Qz13e0 Qz200 Qz136 Qz26 Qz483 Qz1414 Qz487 Qz1e Qzfa Qzeeb Qz2ef Qzeb Qz486 Qz1d0 Qz489 Qza1 Qz1930 Qzf Qz1bf3 Qz15 Qz6f Qz1915 Qzee5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

(* The CALLDATALOAD body keeps a classified scratch cell. *)
Lemma saved_phrase {F} stmt (s t:state 64 F) ev rec fuel r a v:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_observation ev rec a ->saved_word s ev rec a v ->evaluate(stmt,s)=(r,t) ->launch_flow r ->saved_word t ev rec a v.
Proof.
intros Check M Fr Gap Watch (Live & Old) Run Flow.
split;[exact(executing_stack_phrase stmt s t ev rec fuel r Check M Fr (proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Run Flow)|].
exact(eq_trans(saved_phrase_cells stmt s t ev rec fuel r Check M Fr Gap Live Run Flow a Watch)Old).
Qed.
Lemma saved_calldata_body input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->
preserves_phrase Qz15.entry_call start(fun x=>saved_word x ev rec a v)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>saved_word x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y)by(intros x y E;exact(saved_word_data x y ev rec a v E)).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz15.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(saved_phrase p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Old).
split;[exact(proj1(scratch_frame_bank x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
- rewrite K by exact Sa;exact Old. }
apply preserves_bound_call;[exact Same| |].
- apply(saved_writer_cell _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[] eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(saved_phrase calldata_push_end u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good ||contradiction)).
Qed.

(* A nullary-routed opcode whose body keeps a classified cell keeps it across the dispatch (normal or caught). *)
Theorem saved_nullary_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec(op:word 64) f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase Qz15.entry_call start(fun x=>saved_word x ev rec a(memory s a))body ->
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->saved_word s ev rec a(memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->saved_word z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:Qz1d0.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached Qz15.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>saved_word x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>saved_word_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
End Qz23af.

Module Qz23b0.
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
Import Qzeec Qz23af Qz23ae Qz2332 Qze14 Qz12c Qzd Qz362 Qz200 Qz96 Qz136 Qzfc5 Qz1c07 Qz487 Qz1e Qz1c0e Qz1c19 Qz1c0f Qzfa Qzeeb Qz4c7 Qz1bd8 Qz1c25 Qz1bd9 Qz30f Qz1d0 Qz489 Qzf Qz15 Qzaf.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.


(* Reconstruct bank separation from the executing state after each helper. *)
Definition saved_slot (ev rec a:word 64):=w2n rec<=w2n a /\ w2n a+8<=w2n rec+104 /\
exists i,i<=96 /\ a=(rec+n2w i)%w.

Lemma saved_slot_apart {F}(x:state 64 F) ev rec a v:
saved_slot ev rec a ->saved_word x ev rec a v ->cellP x ev rec a v.
Proof.
intros(L & H & _)(W & Old);split;[exact W|split;[|exact Old]].
destruct(proj1(proj2 W))as(b & c & top & B & C & _ & _ & Side).
intros b' c' B' C';rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;lia.
Qed.
Lemma saved_slot_writer {F} stmt (s:state 64 F) ev rec a v:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Fr Gap Slot site f args Check Here x p ls rt o z Visit (Words & _ & Old) Enter Run Good.
apply(saved_slot_apart z ev rec a v Slot).
exact(saved_writer_cell stmt s ev rec a v M Fr Gap (or_introl(proj2(proj2 Slot))) site f args Check Here
x p ls rt o z Visit (conj Words Old) Enter Run Good).
Qed.
Lemma saved_slot_phrase {F}stmt(s t:state 64 F)ev rec fuel r a v:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Slot(W & _ & Old)Run Flow.
apply(saved_slot_apart t ev rec a v Slot).
exact(saved_phrase stmt s t ev rec fuel r a v Check M Fr Gap (or_introl(proj2(proj2 Slot))) (conj W Old) Run Flow).
Qed.

Lemma saved_mload_cell_run {F}(e y:state 64 F) ev rec a v o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->cellP e ev rec a v ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(mload_body_rule e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(saved_slot_writer root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(W & Ba & Old)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(N184:a<>(ev+n2w 184)%w)by(intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+ rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(saved_slot_phrase mload_after_charge x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.
Theorem saved_mload_dispatch_cell {F}(s t:state 64 F) ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct mload_route as(Route & Fn).
apply(nullary_cell_run s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(saved_mload_cell_run (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.
Lemma saved_output_cell_run {F}(start e y:state 64 F)(rev:bool) ev rec a v o:
panSem.code start=guest_table ->reached Qz15.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->
placed_frame_buffer e ev ->guest_arenas e ->cellP e ev rec a v ->
evaluate(output_body rev,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(output_body_rule start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(saved_slot_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(out_kept_cell x z ev rec a v Fr Gap Out K Px).
Qed.
Theorem saved_output_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool) ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_cell_in input ctxt s0 k s t ev rec(n2w(output_byte rev))(output_name rev)(output_body rev)a D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(saved_output_cell_run start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
End Qz23b0.

Module Qz23b1.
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
Import Qz1cd0 Qz116d Qzeec Qz1d87 Qz2264 Qz2266 Qz2265 Qz1d88 Qz23b0 Qz20da Qz20ed Qzd77 Qze14 Qzd Qzb Qz1cc8 Qze93 Qz2e8 Qz362 Qz1d91 Qz45e Qz200 Qz96 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz1c07 Qz487 Qz1cb5 Qzf33 Qzf38 Qz1e Qz95b Qze13 Qz13b8 Qzfa Qzeeb Qz11e9 Qz2ef Qz7ca Qzeb Qz1d0 Qza14 Qz1170 Qzf2c Qza0 Qza1 Qz1930 Qz1e3 Qzf Qz1d85 Qz1ced Qz15 Qz6f Qza01 Qzee5 Qz9b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.




Theorem saved_lookup_tail_cell (ext:bool) input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->storage_key_order bs tx) ->
reached Qz15.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
saved_slot ev rec x ->operand_untouched ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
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
{ exact(saved_slot_phrase chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(saved_slot_phrase chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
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
(Qz1e3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qz1e3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(saved_slot_phrase T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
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
(Qz1e3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(get_account_high_k input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1e3.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(saved_slot_phrase T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
Qed.
Theorem saved_account_dispatch_cell input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
saved_slot ev rec addr ->handler_outside ev rec addr ->operand_untouched ev addr ->w2n rec<=w2n addr ->
cellP s ev rec addr(memory s addr) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=dispatch_entry s(n2w op)).
pose proof(reached_dispatch_entry _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal (@memory_globals _)Eq) Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct account_charge_checked as(Cc & Ka & Kc).
exact(saved_lookup_tail_cell false input ctxt s0 k _ bal_charge bal_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape (proj1 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct account_charge_checked as(Cc & Ka & Kc).
exact(saved_lookup_tail_cell false input ctxt s0 k _ bal_charge Qz1d87.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape (proj2 account_tails_checked) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct (proj2 size_checks) as(Cc & Ka & Kc).
exact(saved_lookup_tail_cell true input ctxt s0 k _ size_charge size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape (proj1 size_checks) Cc Ka Kc (fun _=>Order) Visit (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main sys en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _ (f_equal (@memory_globals _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main sys en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _ (f_equal (@memory_globals _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qz23b1.

Module Qz23b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2301 Qz23ab Qz21dd Qz23ad Qz1d88 Qz207e Qz22f0 Qz1a70 Qz23b1 Qz2328 Qz23b0 Qz232d Qz1f5d Qzd77 Qzf1f Qz12c Qzd Qz362 Qz13e3 Qz45e Qzda6 Qz200 Qz96 Qz136 Qzd9f Qz1bc3 Qzd6c Qz1ae7 Qz1c07 Qz1cb5 Qzfa Qz7ca Qz1d0 Qz18d2 Qz1e3 Qzf Qz15 Qz1b2b Qza01.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Lemma regions_to_reserved (s t:S) bs tx msg fence first:
preserves_regions s t bs tx msg fence first ->preserves_reservations s t bs tx msg fence first.
Proof.
intros Keep owns R;destruct(Keep owns R)as(more & T & Add).
exact(runtime_table_restriction t bs tx msg fence first more owns Add T).
Qed.

(* The live child and suspended callers share the two warm handles. *)
Lemma saved_handles (s t:S) ev msg:
child_message_links s ev msg ->child_message_links t ev msg ->
(forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell s ev i) ->
forall i,i=152 \/i=160 ->gas_cell t msg i=gas_cell s msg i.
Proof.
intros(A & B)(C & D)Keep i E.
rewrite !load_cell_word;destruct E as[->| ->];
[rewrite <-C,<-A;rewrite <- !load_cell_word;exact(Keep 168 (or_introl eq_refl))|
rewrite <-D,<-B;rewrite <- !load_cell_word;exact(Keep 176 (or_intror eq_refl))].
Qed.

Lemma saved_handle_site (s:S) ev rec i:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
(i=168 \/i=176) ->let a:=(ev+n2w i)%w in
kept_class ev rec a /\handler_outside ev rec a /\operand_untouched ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _) Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.

Theorem saved_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(op=49 \/op=63 \/op=59) ->
reached Qz15.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
saved_callers bs tx msg fence first s ->saved_callers bs tx msg fence first t.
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
refine(saved_observed s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) N (proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt)) Obs _ _ _ Saved).
- apply regions_to_reserved.
exact(account_dispatch_regions input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo items
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
- intros i I;destruct I as[<-|I].
+ exact(proj1(proj2(account_dispatch_records input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call))).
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
Qed.
End Qz23b2.

Module Qz23b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz238d Qz2331 Qz207e Qz2271 Qz238f Qz2263 Qz226a Qz1f5d Qz21c9 Qz1f71 Qzd77 Qz12c Qzd Qz13e3 Qz45e Qz200 Qz206 Qz136 Qzd9f Qz490 Qz26 Qz1bc3 Qzd6c Qz1ae7 Qz487 Qz1e Qz13b8 Qzfa Qz2ef Qz7ca Qz1d0 Qza0 Qz279 Qz1e3 Qzf Qz15 Qza01 Qzaf Qzb4.
Import Qz234a Qzf57 Qz23a9 Qz23a8 Qz2275 Qz2330 Qz23b2 Qz118b Qz1f5e Qz36a Qz13e1 Qz1b20.
Import Qz1a0 Qz23a2 Qz233d Qz2259 Qz2257 Qzf76 Qz1b30 Qz1b17 Qz96 Qz30f.
Import Qz1a70 Qz21e3 Qz1f6b Qz3c6 Qz122e Qz13e2 Qz363 Qz352 Qzf1f Qzf0e.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma setup_upper (s pre:S) ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
above_active_frame s pre ev ->record_words s pre rec ->
gas_cell pre ev 112=gas_cell s ev 112 ->
upper_switch s pre ev rec.
Proof.
intros Nest X Hp Hi Ok High Keep Slot.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Packet:forall a,owned_packet_cell s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(reject_watch_seed s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab & k & n' & ord & cap & size & stride & Tab & _ & _ &
(p & data & count & mx & L & _ & Low & Room & _) & _).
pose proof Fr as(Floor & Roof & _).
change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
refine(conj High(conj Keep(conj _ _))).
- intros q P i I;rewrite L in P;injection P as <-;apply Packet.
+ right;exists p;split;[exact L|exists i;split;[cbn;lia|reflexivity]].
+ rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i [<-|[<-|I]].
+ apply Packet;[left;exists tab;split;[exact Tab|now left]|].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ exact Slot.
+ destruct(saved_handle_site s ev rec i Fr Gap (proj1 X) ltac:(cbn in I;lia))as(K & Hand & Unt & Lev & Cell).
assert(Ne:forall j,j=32 \/j=40 ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j Off Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
exact(proj2(proj2(proj2(proj1 Ok rec _ Fr Gap
(conj K(conj Unt(conj Lev(conj (Ne 32 (or_introl eq_refl))(Ne 40(or_intror eq_refl)))))) Hand Cell)))).
Qed.

Lemma upper_trans (s x t:S) ev rec:
upper_switch s x ev rec ->upper_switch x t ev rec ->upper_switch s t ev rec.
Proof.
intros (H & R & L & S0)(H' & R' & L' & S1).
refine(conj(fun a A=>eq_trans(H' a A)(H a A))(conj (record_trans s x t rec R R')
(conj _ (fun i I=>eq_trans(S1 i I)(S0 i I))))).
intros p P i I.
exact(eq_trans (L' p (eq_trans (S0 88 (or_introl eq_refl)) P) i I) (L p P i I)).
Qed.

(* This interface deliberately mentions only one push. The history of
   older suspended calls is discharged once, here. *)
Definition switch_evidence (pre t:S) bs tx msg fence first:Prop:=
exists ev rec tail child next,
current_chain pre ev rec tail /\current_chain t child next ((ev,rec)::tail) /\
upper_switch pre t ev rec /\preserves_reservations pre t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell pre msg i) /\
remaining_links t tx /\holds(suspended_output ev next)(memory t) /\
target_location t child msg bs /\
(gas_cell t next 16=panSem.Word(n2w 2) ->gas_cell t child 112=gas_cell t next 40).

Lemma setup_switch (s pre t:S) ev rec tail root stack bs tx msg fence first:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->child_message_links s ev msg ->full_packet s ev rec ->
reserved_log s bs tx msg fence first ev ->
startup_stack pre ev rec ->upper_switch s pre ev rec ->
preserves_regions s pre bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) ->
launcher_state bs tx msg fence first s ->
switch_evidence pre t bs tx msg fence first ->launcher_state bs tx msg fence first t.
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
exact(switch_launcher s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log
(upper_trans s pre t ev rec Up Up')
(preserve_reservations_trans s pre t _ _ _ _ _ (regions_to_reserved _ _ _ _ _ _ _ Pres) Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks) Out Target Tag Old).
Qed.
End Qz23b3.

Module Qz23b4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzb Qz12c Qz136 Qz96 Qz769 Qzda6 Qz3c6 Qz122d Qz1d1 Qzf Qzd.
Open Scope N_scope.

Definition output_fits_call {F}(s:state 64 F) ev:Prop:=
exists off size,has_word s(strlit "out_start")off /\has_word s(strlit "out_size")size /\
(size=n2w 0 \/w2n off+w2n size<=w2n(load_table(memory s)ev 32)).

Lemma output_at_resume {F}(s site ready entry:state 64 F) ev cr sp:
frame_record ev ->w2n sp<=w2n ev ->
gas_cell site ev 216=panSem.Word(n2w 0) ->has_word site(strlit "child_mark")sp ->
same_slots [strlit "out_start";strlit "out_size"] s site ->
gas_cell site ev 32=gas_cell s ev 32 ->
same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] site ready ->
(forall m,has_word ready(strlit "child_mark")m ->gas_cell entry cr 48=panSem.Word m) ->
(forall m,has_word ready(strlit "out_start")m ->gas_cell entry cr 72=panSem.Word m) ->
(forall m,has_word ready(strlit "out_size")m ->gas_cell entry cr 80=panSem.Word m) ->
(forall a,w2n ev<=w2n a ->memory entry a=memory site a) ->
output_fits_call s ev ->holds(suspended_output ev cr)(memory entry).
Proof.
intros (_ & Roof & _) Le Zero Mark Keys Len Slots Child Off Size High (a & b & A & B & Bound).
change(w2n ev+280<=2965299200)in Roof.
assert(At:gas_cell entry cr 48=panSem.Word sp).
{ apply Child;unfold has_word;rewrite Slots by(cbn;auto);exact Mark. }
assert(O:gas_cell entry cr 72=panSem.Word a).
{ apply Off;unfold has_word;rewrite Slots,Keys by(cbn;auto);exact A. }
assert(Z:gas_cell entry cr 80=panSem.Word b).
{ apply Size;unfold has_word;rewrite Slots,Keys by(cbn;auto);exact B. }
assert(H:forall i,i<=216 ->gas_cell entry ev i=gas_cell site ev i).
{ intros i I;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(eq_trans(H 216 ltac:(lia))Zero)|].
rewrite (load_cell_word entry cr 48)in At;injection At as Eq.
rewrite (load_cell_word entry cr 72)in O;injection O as EqO.
rewrite (load_cell_word entry cr 80)in Z;injection Z as EqZ.
pose proof(eq_trans(H 32 ltac:(lia))Len)as Same.
rewrite !load_cell_word in Same;injection Same as EqL.
rewrite Eq,EqO,EqZ,EqL;auto.
Qed.
End Qz23b4.

Module Qz23b5.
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
Import Qzd9 Qz1d8 Qzef5 Qz12c Qz2d4 Qzd Qzb Qz9c5 Qz136 Qzc4 Qz11 Qz1d1 Qz1e MessageFields Qz27b Qz37e Qz1dd Qzf70 Qz1d0 Qza0 Qza1 Qzf02 Qzf Qz99 Qz27c Qzc7 Qz171.
Open Scope N_scope.

Lemma output_launch_exit {F} root(start s t:state 64 F)m ret :
code s=guest_table ->has_word s(strlit "cm")m ->reached root start launch_tail s ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists entry pushed value,reached root start(function_body guestFn_start_child)entry /\
evaluate(function_body guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
state_frame t=state_frame pushed /\state_frame entry=state_frame s /\has_word entry(strlit "cm")m /\has_word entry(strlit "kind")(n2w 1) /\
scalar_locals entry resume_args /\same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t)) in E.
destruct(call_then_return _ _ _ _ _ _ E) as(vs & p & ls & rt & rv & z & A & L & Body & Exit).
rewrite evaluate_eqn in Exit;cbn [evaluate_body eval]in Exit;injection Exit as _ <-.
assert(Tick:clock s<>0).
{ destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (discard "start_child" launch_args) eq_refl) E) as(mid & Call & _).
intro Z;rewrite evaluate_eqn in Call;cbn [discard evaluate_body] in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:Qz1d0.entry_call s (strlit "start_child")launch_args p ls rt) by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(start_scalar_inputs s vs p ls rt C L) as Keys.
cbn [launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval] in A.
change(eval s (Var Local(strlit "cm"))) with (FLOOKUP(locals s)(strlit "cm")) in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k) eqn:? in A;[|discriminate A] end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(start_program,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key [<-|[<-|[<-|[]]]];symmetry;assumption.
Qed.

Local Opaque evaluate.
Theorem output_open_caller {F} root(start s t:state 64 F) msg ret:
reached root start(function_body guestFn_start_child)s ->has_word s(strlit "cm")msg ->
has_word s(strlit "kind")(n2w 1) ->scalar_locals s resume_args ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start open_target u /\evaluate(open_target,u)=(Some(panSem.Return ret),last) /\
memory_globals u=memory_globals s /\memory_globals t=memory_globals last /\
has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1) /\scalar_locals u(strlit "csnap"::resume_args) /\same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Body & ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(Mu:has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1))
by(unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(child_prelude,u)=(None,u)).
{ rewrite evaluate_eqn;cbn [child_prelude function_body guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(seq_return_after child_prelude _ u last ret (fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body)
as(z & First & Guard);rewrite P in First;injection First as <-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(raise_guard_passed g q _ _ _ eq_refl Guard)as Pass end.
destruct(after_raise_guard _ _ _ _ _ _ _ Guard)as(_ & Tail).
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key [<-|[<-|[<-|[]]]];unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key [<-|In].
+ exists(n2w 0);unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(Scalars key In)as(w & Val);exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn [resume_args List.map List.In]in In;intuition discriminate|exact Val].
Qed.

Theorem output_open_resume {F} root(start s t:state 64 F) m ret:
code start=guest_table ->has_word s(strlit "cm")m ->reached root start Qz27b.launch_tail s ->
evaluate(Qz27b.launch_tail,s)=(Some(panSem.Return ret),t) ->
exists en opened frame ready endcall rv,reached root start(function_body guestFn_frame_open)en /\has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 1) /\memory_globals en=memory_globals s /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start after_open ready /\state_frame ready=state_frame opened /\scalar_locals ready(strlit "csnap"::resume_args) /\
evaluate(after_open,ready)=(Some(panSem.Return rv),endcall) /\memory_globals t=memory_globals endcall /\same_slots [strlit "child_mark";strlit "out_start";strlit "out_size"] s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(path_code _ _ C0 _ _ Site)as C;destruct(output_launch_exit root start s t m ret C Cm0 Site Exec)as(st & pushed & rv & Reach & Child & End & EntryFrame & Mc & Kind & Keys & Slots).
destruct(output_open_caller root start st pushed m rv Reach Mc Kind Keys Child)as(caller & endcall & At & Run & Data & Exit & Cm & K & Scalars & Kept).
assert(Cc:code caller=guest_table)by(exact(path_code _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" open_arguments)after_open,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" open_arguments)after_open)caller)in At.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn [discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:Qz1d0.entry_call caller(strlit "frame_open")open_arguments p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn [open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,frame_open_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(memory_globals caller=memory_globals s);exact(eq_trans Data(f_equal (@memory_globals _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans (f_equal (@memory_globals _)End) Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.

Local Opaque evaluate guest_table.

(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
Theorem resume_output_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok)(s t:state 64 F) rec ret:
R after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,R(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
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
split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem resume_output_marks {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "out_start")m ->gas_cell entry rec 72=panSem.Word m) /\
(forall m,has_word s(strlit "out_size")m ->gas_cell entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof. exact(resume_output_marks_R(reached root start)(reached_closed root start fs_ok)s t rec ret). Qed.
End Qz23b5.

Module Qz23b6.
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
Import Qzddd Qz257 Qz196e Qz12c Qz96 Qzf Qzd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example opening_registered:
forallb(fun k=>forallb(entry_ok k opening_calls)(functions guestAst) &&
keeps_key k opening_calls (function_body guestFn_frame_open))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma opening_keeps_registered {F}(en opened entry s:state 64 F) frame:
code en=guest_table ->
globals en=globals s |+ (strlit "scratch_ptr",ValWord frame) ->
globals entry=globals opened ->
forall v,evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return v),opened) ->
forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key.
Proof.
intros M E G v Body key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C B].
rewrite G,(run_keeps_key key _ C (function_body guestFn_frame_open,en) M B _ _ Body);cbn[snd];rewrite E.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz23b6.

Module Qz23b7.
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
Import Qz23a7 Qz21d7 Qz23a3 Qz23a2 Qz23b3 Qz12c Qzd Qz258 Qz13e3 Qzda6 Qz18e Qz96 Qz2d0 Qz136 Qzd9f Qz1b31 Qz4f7 Qzf73 Qz1e Qzddd Qz2d2 Qzf0c Qz2ef Qzee1 Qz1d0 Qza0 Qza1 Qzf03 Qz4ae Qzecf Qzf Qz982 Qzf68 Qzaf.
Import Qz36a Qz13b8 Qz363 Qz13e2 Qz352.
Import Qz23b4 Qz23b5 Qz3c6 Qz122d.
Import Qz23b6 Qz196e.
Import Qz21d9 Qz1f63 Qz4fb Qz788 Qz257 Qzdfe Qze0d Qz1a0.
Import Qz1c65 Qz13c4 Qz13c3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma upper_spill (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
upper_switch s t ev rec ->spill_chain t ev rec ((ev,rec)::tail).
Proof.
intros (_ & _ & C) N (Hi & Keep & _).
refine(transport_spill_links s t ev rec _ _ C (proj1(nested_link_cells _ _ _ _ _ N)) _).
intros a ([(i & Small & ->)|Above] & _).
- apply Keep;lia.
- exact(Hi a Above).
Qed.

Definition start_mode (quiet:bool) (entry:S) (child cr msg:word 64):Prop:=
if quiet then quiet_transfer entry msg
else nested_transfer_rows entry msg /\scratch_order (w2n cr)(globals entry) /\
fresh_logs_above entry child (cr+n2w 103)%w.

Definition child_entry_mode (quiet:bool) (s t:S) ev rec tail root stack:Prop:=
exists entry final child cr msg out,
reached begin_generic s(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
gas_cell entry child 112=panSem.Word msg /\start_mode quiet entry child cr msg /\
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

Theorem child_entry_mode_at (quiet:bool) (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode quiet s t ev rec ->
(if quiet then True else launch_rows s) ->
child_entry_mode quiet s t ev rec tail root stack.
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
assert(Q:start_mode quiet entry child cr msg).
{ destruct quiet.
- exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell Qt).
- split.
+ apply NNPP;intro Miss.
refine(missing_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss Rows).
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

Definition child_entry:=child_entry_mode true.
Theorem child_entry_at (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site s t ev rec ->
child_entry s t ev rec tail root stack.
Proof.
intros C N M A F G S0 L Site.
exact(child_entry_mode_at true s t ev rec tail root stack C N M A F G S0 L Site Logic.I).
Qed.
End Qz23b7.

Module Qz23b8.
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
Import Qz23b7 Qz21d7 Qz23a3 Qz23b4 Qz21d3 Qz23a2 Qz23b3 Qz12c Qzd Qz2e6 Qz13e1 Qz13e2 Qz96 Qz136 Qz36a Qzd9f Qz26 Qz3c6 Qz377 Qz1cba Qz1e Qz2ef Qzee1 Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz1d01 Qz1b3b Qz363 Qz982 Qz122d Qzb4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if a precompile has run and marked the new frame done, the
   suspended frames and the links of the active record are observable. *)
Lemma quiet_start_links input ctxt s0 k (s t:S) child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell s child 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,observed_link child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->gas_cell t cr i=gas_cell s cr i) /\
gas_cell t child 112=gas_cell s child 112.
Proof.
intros D R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D R (or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall a,observed_link child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
refine(startup_protected_cell s t child cr a out M Em Ev Cur Fr Gap _
(quiet_protect input ctxt s0 k D s child cr msg R Ev Cur Fr Lo Gap Ptr Q a (or_intror A)) Run).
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
+ intros en z r Rp Frame Body Flow.
refine(initialized_quiet_prologue_observed_lh input ctxt s0 k en child msg _ r z D
(reached_trans _ _ _ _ _ _ R Rp) _ Fr _ _ _ _ Body Flow).
* change(active_child(state_frame en)child);now rewrite Frame.
* rewrite frame_slot_offset by lia;lia.
* left;left;left;rewrite frame_slot_offset by lia;lia.
* change(gas_cell(state_frame en)child 112=panSem.Word msg);now rewrite Frame.
* change(quiet_transfer(state_frame en)msg);now rewrite Frame.
- refine(proj2(startup_protected_cell s t child cr (child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ intros en z r Rp Frame Body Flow.
refine(initialized_quiet_prologue_observed_lh input ctxt s0 k en child msg _ r z D
(reached_trans _ _ _ _ _ _ R Rp) _ Fr _ _ _ _ Body Flow).
* change(active_child(state_frame en)child);now rewrite Frame.
* rewrite frame_slot_offset by lia;lia.
* right;exists 112;auto.
* change(gas_cell(state_frame en)child 112=panSem.Word msg);now rewrite Frame.
* change(quiet_transfer(state_frame en)msg);now rewrite Frame. }
refine(proj1(Watch (cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Definition active_switch (s t:S) ev rec tail:Prop:=
exists child cr msg,
current_chain t child cr ((ev,rec)::tail) /\
gas_cell t cr 16=panSem.Word(n2w 1) /\
upper_switch s t ev rec /\
gas_cell t child 112=panSem.Word msg /\
transfer_arguments s t msg /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
(output_fits_call s ev ->holds(suspended_output ev cr)(memory t)).

Theorem child_started input ctxt s0 k (s t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) begin_generic s ->
frame_record ev ->w2n rec+104<=w2n ev ->log_between s ev rec ->
child_entry s t ev rec tail root stack ->active_switch s t ev rec tail.
Proof.
intros D R Fr0 Sep Log (entry & final & child & cr & msg & out & At & Run & End & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & Args & _ & _ & _ & _ & Tag & Chain & Nest & Up & Output & _).
destruct(quiet_start_links input ctxt s0 k entry final child cr msg out D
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
End Qz23b8.

Module Qz23b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2335 Qz21d7 Qz12c Qz136 Qz96 Qz1eda Qz9b.
Open Scope N_scope.

(* DELEGATECALL inherits the address of the previous message.
   STATICCALL uses the masked address inside the parent's scratch frame. *)
Lemma recipient_key {F}(en t:state 64 F) ev pm addr (child cm rec:word 64) bs:
frame_record ev ->w2n rec+104<=w2n ev ->gas_cell en pm 32=panSem.Word addr ->
separated_block_account_key bs addr ->quiet_recipient en ev pm ->
transfer_arguments en t cm ->w2n child+280<=w2n cm ->w2n cm+176<=w2n rec ->
exists to,gas_cell t cm 32=panSem.Word to /\separated_block_account_key bs to /\
w2n child+280<=w2n(cm+n2w 32)%w.
Proof.
intros (Floor & Roof & _) Gap Cell Key (sender & recipient & From & To & Place) Args Above Size.
change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Floor.
exists recipient;split;[exact(proj2(Args sender recipient From To))|split].
- destruct Place as[->|Field].
+ right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
+ rewrite Cell in Field;injection Field as <-;exact Key.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz23b9.

Module Qz23ba.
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
Import Qzf76 Qz23b8 Qz23b7 Qz2330 Qz23b4 Qz21e3 Qz2335 Qz23b9 Qz233d Qz1a70 Qz23a2 Qz23b3 Qz1f5e Qz12c Qzf7b Qz96 Qz136 Qz36a Qz1e Qz2ef Qza1 Qz196e Qz1a68 Qzf Qzf7a Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition switch_heap (pre t:S) bs tx msg fence first:Prop:=
preserves_reservations pre t bs tx msg fence first /\
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell pre msg i) /\
remaining_links t tx.

(* The new frame has a call tag. A creation continuation therefore
   contributes no extra link at the top of the chain. *)
Lemma quiet_switch_evidence (pre en t:S) ev rec tail pm bs tx msg fence first:
memory_globals pre=memory_globals en ->current_chain pre ev rec tail ->
frame_record ev ->w2n rec+104<=w2n ev ->target_location en ev msg bs ->
gas_cell en ev 112=panSem.Word pm ->quiet_recipient en ev pm ->
active_switch en t ev rec tail ->output_fits_call en ev ->
switch_heap pre t bs tx msg fence first ->switch_evidence pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap (p & addr & Ptr & Field & Key & _) Pm Quiet
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits (Pres & Msg & Marks).
rewrite Pm in Ptr;injection Ptr as <-.
destruct(recipient_key en t ev pm addr child cm rec bs Fr Gap Field Key Quiet Args Low High)
as(to & Dest & Safe & Place).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj (Out Fits)(conj _ _)))))))).
- unfold upper_switch,above_active_frame,record_words,gas_cell.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.

(* When startup continues into the child interpreter its heap is still
   exactly the heap at frame_start. A loss therefore requires a done frame. *)
Lemma quiet_child_done (pre en t:S) ev rec tail root stack bs tx msg fence first hp:
mapped en ->memory_globals pre=memory_globals en ->
memaddrs t=memaddrs pre ->be t=be pre ->
heap_ptr_at pre hp ->w2n tx+72<=w2n hp ->w2n msg+176<=w2n hp ->w2n hp<=scratchStart ->
remaining_links pre tx ->child_entry en t ev rec tail root stack ->
~switch_heap pre t bs tx msg fence first ->done_word t.
Proof.
intros M E Dom Byte Hp Tx Msg Hi Marks
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
Above & Size & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low) Bad.
destruct(quiet_start_control entry final child cm out (path_mapped _ _ _ _ M At)
Ev Ptr Q Run)as[Done|Data];[exact(done_word_frame final t End Done)|].
exfalso;apply Bad.
pose proof(eq_trans End Data)as Back.
assert(K:forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;rewrite(f_equal snd Back:globals t=globals entry),(f_equal snd E:globals pre=globals en);exact(Keys k I). }
assert(H:forall a,w2n a+8<=scratchStart ->memory t a=memory pre a).
{ intros a A;rewrite(f_equal fst Back:memory t=memory entry),(f_equal fst E:memory pre=memory en);apply Low;lia. }
split;[intros owns Rt;exact(runtime_tables_heap_frame pre t _ _ _ _ _ _ Rt Dom Byte K H)|split].
- intros i I;apply H;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals pre)(strlit "heap_ptr"))by(apply K;now left).
exact(launcher_low_marks pre t tx hp (eq_trans Key Hp) Tx Hi Key Dom Byte H Marks).
Qed.
End Qz23ba.

Module Qz23bb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f61 Qz21da Qz1f5f Qz1cbe Qz12c Qzd Qzb Qz96 Qz136 Qzd9f Qz1eda Qz1d1 Qz1e Qzfa Qzf Qz1197 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21db Qz233c Qz226d Qz2272 Qz1f60 Qz30f Qz2ef Qz1832 Qz1d0 Qz489 Qz490 Qz1c44.
Import extra.


Import Qz233f Qz2340 Qz12b Qz2da Qz2090 Qz459 Qz248 Qza1 Qzc4 Qz36b.
Import Qz2341.
Lemma preceding_path site (x:S) q h:
caller_path account_mark site x q h ->
forall p,preceding q=Some p ->exists y,caller_path account_mark site x p y.
Proof.
intros Path;induction Path;intros p EQ.
{ destruct site;cbn[preceding]in EQ;rewrite H in EQ;discriminate EQ. }
all:cbn[preceding]in EQ;rewrite H in EQ.
all:destruct(account_mark _)eqn:E in EQ;[injection EQ as <-;eexists;econstructor;eassumption|now apply IHPath].
Qed.

Lemma create_argument (h x:S) ev bs site args p ls rt:
mapped h ->active_child x ev ->
reached(creation_prefix false)h site x ->calls_here site(strlit "get_account")args ->
Qz1d0.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
gas_cell x ev 112=gas_cell h ev 112 ->
exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr.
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
End Qz23bb.

Module Qz23bc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz2331 Qz2387 Qz21e3 Qz2275 Qz2349 Qz233e Qz2390 Qz21dc Qz226c Qz2388 Qz2270 Qz233d Qz234a Qz21e1 Qz225a Qz225b Qz226a Qz21e2 Qz1f5d Qzd77 Qz1cbe Qz12c Qzd Qz157f Qzfa6 Qzfa2 Qz13e3 Qz45e Qz136 Qz2da Qz24e Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz487 Qz1f40 Qzf33 Qzf57 Qz1e Qze13 Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qzf85 Qz1e2 Qz2090 Qzaf Qzb4.
Import Qz489 Qz96 Qz483.
Import Qz233f Qz1cc6.
Import Qz237a.
Import Qz1c07 Qz362 Qz21e0.
Import Qz769 Qz2345 Qz2259 Qz1c4c Qzee9 Qzf76 Qz1d8a Qz9b Qzda6.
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



Lemma clear_context ev rec (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
clear_step x z ev ->Live ev rec (ev+n2w 112)%w x ->
Live ev rec (ev+n2w 112)%w z /\record_words x z rec.
Proof.
intros Fr Gap Before After (G & D & B & W) ((Wa & ((Rows & Cache) & aa & ak & Linked) & Tx & Saved) & Bf & Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->gas_cell z ev i=gas_cell x ev i).
{ intros i Bound N1 N2 N3;unfold gas_cell;apply W;intros j J Eq.
apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
assert(High:above_active_frame x z ev).
{ intros a A;apply W;intros i I;apply above_field_disjoint;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->gas_cell z ev i=gas_cell x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ intros i I;unfold gas_cell;apply W;intros j J Eq;apply(f_equal (@w2n 64))in Eq.
pose proof(w2n_lt ev);pose proof(w2n_lt rec);destruct Fr as(_ & Top & _).
change(w2n ev+280<=2965299200)in Top;cbn in J;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);lia. }
split.
2:{ split.
- unfold placed_frame_buffer,load_table in Bf|-*;unfold gas_cell in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold guest_arenas,arena_pointers;rewrite G;exact Ga. }
split.
- refine(proj1(watch_refund s x bs tx msg fence first ev rec (ev+n2w 112)%w Fr Gap _ x z G D B _ (conj Wa(refund_same x x eq_refl)))).
+ intros i I Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;lia.
+ intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto.
- split.
+ split.
* split.
-- intros L Seed;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
* exists aa,ak;exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) D B Low Handles).
+ split;[exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) D B Low)|].
exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx
(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End Qz23bc.

Module Qz23bd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qz1a0 Qzf14 Qzf33 Qz170b Qzf11 Qzf1f Qzd81 Qzf98 Qz55a Qz769 Qza12 Qz96 Qzd9f Qz12c Qza0f.
Open Scope N_scope.


Import Qze32 Qz9b Qz2345 Qz136 Qzee9 Qzb4 Qza0c.
Import HostMemory.
Import Parameters.
Import finite_map.

Lemma warm_row_header {F}(s:state 64 F) hp ev a b:
child_access_rows s hp ev a b ->
let tab:=load_table(memory s)ev 168 in
tab=table_address a /\load_table(memory s)tab 48=array_order(table_arrays_at a) /\
load_table(memory s)tab 80=n2w(array_capacity(table_arrays_at a)).
Proof.
intros(Pa & _ & _ & _ & Ra & _) tab.
destruct(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold tab;rewrite <-Pa;unfold load_table;unfold gas_cell in Order,Cap;rewrite Order,Cap;repeat split;reflexivity.
Qed.

Lemma warm_row_grows {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev a b hp stop key:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
warm_relative_key s(load_table(memory s)ev 168)key ->
warm_relative_key t(load_table(memory t)ev 168)key.
Proof.
intros(_ & (p & R) & _)(_ & (q & T) & _) H N Grow (x & X & K).
pose proof(heap_fold s hp x H X)as ->.
destruct(warm_row_header s p ev a b R)as(A & B & C).
destruct(warm_row_header t q ev a b T)as(D & E & Fld).
exists stop;split;[exact N|].
rewrite B,C,A in K;rewrite E,Fld,D.
destruct K as[[Low|(Hi & Al & Room)]|Outer];[left;now left|left;right;repeat split;auto;lia|now right].
Qed.

Lemma clear_linked_rows (s t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first ev a b:
frame_record ev ->clear_step s t ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Fr(G & D & B & W) Link.
refine(linked_driver_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link ltac:(intros;now rewrite G) D B _ _).
- intros addr Low;apply W;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
- intros i J;unfold gas_cell;apply W;intros j Small Eq.
apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
Qed.
End Qz23bd.

Module Qz23be.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2380 Qz21e0 Qz2381 Qz2386 Qz2276 Qz21e3 Qz2275 Qz2349 Qz21dc Qz233d Qz2340 Qz2272 Qz226a Qz1f5d Qzd77 Qz1cbe Qzd Qzb Qz157f Qz45e Qz96 Qz136 Qz24e Qzd9f Qz490 Qz26 Qz1eda Qzd6c Qz11a8 Qz1c07 Qzf57 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz1e2 Qzaf Qz9b.
Import Qz12c Qz1cd0 Qza14 Qz21dd.
Import Qz23bb Qz233f Qz1cc6.
Import Qz23bc Qz2345 Qz2346 Qz2331 Qz13e3 Qzb4 Qz1cc8 Qz233e.
Import Qz23bd Qz1ce9 Qz1d85 Qz1ccf Qzf98 Qz769 Qzf33 Qz1a0.
Import Qz1a68 Qz1abe Qzee9.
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



Theorem post_getter input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz15.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->separated_block_account_key bs target ->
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- refine(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post
Fr Gap Clear Before After eq_refl eq_refl eq_refl _).
exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Run in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(key_facts_of_lookup g bs tx target Read KeyArg)as(Kp & Kb).
destruct(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run ltac:(lia) St RM Floor target Kp Kb Addr)as(Preserve & High).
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
destruct(Preserve owns Rg)as(more & Rz & Ext).
exists more;exact(conj(owning_state_frame z post bs tx msg fence first more eq_refl Rz)Ext).
- intros key Safe.
destruct L as((_ & (_ & aa & ak & Linked) & _) & _).
pose proof(clear_linked_rows pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(account_read_post input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr KeyArg Fr AtG Sp ltac:(lia) Run)as(_ & AtZ).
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
apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
Qed.
End Loss.
End Qz23be.

Module Qz23bf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz238c Qz238b Qz2275 Qz2349 Qz2388 Qz238f Qz226a Qzd77 Qz1cbe Qzd Qz362 Qz45e Qz136 Qz11e8 Qz24e Qz490 Qz1c07 Qzf57 Qz1e Qze13 Qz11e9 Qz7ca Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qzf Qz15 Qzf85 Qzaf.
Import Qz2272.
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


Definition paid_account_failure (h:S) f0 ev:Prop:=
exists u a site f args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "get_account" \/f=strlit "is_account_alive") /\calls_here site f args /\
reached(before_mark funds_mark(function_body f0))h site x /\Live ev u a x /\
Qz1d0.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.

Theorem paid_accounts_only input ctxt s0 k sys h op ev lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let f0:=opcode_decl op in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->mapped h ->state_frame h=state_frame s ->guest_arenas s ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
paid_leaf_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
paid_account_failure h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Cold & Site & Bad & Sender & Lost).
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
exfalso.
assert(Mark:price_leaf site=true).
{ destruct Names as[W|[->|N]];[rewrite(proj1(Site W));reflexivity| |contradiction].
unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
h x site (proj1 Mh) At Mark)as(mid & Price & Tail).
assert(Entry:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)
(conj(setup_message bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
(proj1 Cell)Root)Ix)). }
destruct(paid_price_reached op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(pricing_ready input ctxt s0 k sys h mid x f0 funds_mark (masked_operand_name op) (paid_tail op)
site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order
(proj2(paid_route op Op)) Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold(fun Eq _=>Bad Eq)))).
Qed.
End Loss.
End Qz23bf.

Module Qz23c0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz238c Qz238b Qz2275 Qz2349 Qz2388 Qz238f Qz226a Qzd77 Qz1cbe Qzd Qz362 Qz45e Qz136 Qz11e8 Qz24e Qz490 Qz1c07 Qzf57 Qz1e Qze13 Qz11e9 Qz7ca Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qzf Qz15 Qzf85 Qzaf.
Import Qz1e3 Qz2ef Qzb Qz2276 Qz1f5d Qz1eda Qz157f Qz26 Qzd6c Qz1e2 Qz23bf.
Import Qz2272.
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


Definition paid_key_failure (h:S) f0 ev:Prop:=
exists u a site f args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "get_account" \/f=strlit "is_account_alive") /\calls_here site f args /\
reached(before_mark funds_mark(function_body f0))h site x /\Live ev u a x /\
Qz1d0.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->~exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\
separated_block_account_key bs addr) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.


Theorem reduce_paid_getter input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
paid_account_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
paid_key_failure h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Sender & Lost).
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split].
intros -> (target & Addr & Mode);apply Lost.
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
refine(paid_getter input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
Qed.
End Loss.
End Qz23c0.

Module Qz23c1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz238c Qz238b Qz2275 Qz2349 Qz2388 Qz238f Qz226a Qzd77 Qz1cbe Qzd Qz362 Qz45e Qz136 Qz11e8 Qz24e Qz490 Qz1c07 Qzf57 Qz1e Qze13 Qz11e9 Qz7ca Qz1cf4 Qz30f Qz1d0 Qza1 Qzf Qz15 Qzf85 Qzaf.
Import Qz1e3 Qz2ef Qzb Qz2276 Qz1f5d Qz1eda Qz157f Qz26 Qzd6c Qz1e2 Qz23bf.
Import Qz2272.
Import Qz23c0 Qz2340 Qz21e3 Qz1f60 Qzd9f Qz21dc Qza0.
Import Qz2380.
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


Definition paid_alive_failure (h:S) f0 ev:Prop:=
exists u a site args x p ls rt val z,
frame_record ev /\w2n u+104<=w2n ev /\
copy_clear ev u a /\handler_outside ev u a /\cellP s ev u a(memory s a) /\
calls_here site(strlit "is_account_alive")args /\
reached(before_mark funds_mark(function_body f0))h site x /\Live ev u a x /\
Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w /\
~Live ev u a z.


Theorem reduce_paid_sender (h:S) op ev:
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->target_location s ev msg bs ->
paid_key_failure s bs pl rows n bo arr tx log buf address msg fence first lo h (opcode_decl op) ev ->
paid_alive_failure h (opcode_decl op) ev.
Proof.
intros Op M Ev E Ga Root Tables Loc
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Bad & Site & Lost).
destruct Names as[->| ->].
- exfalso;apply(Bad eq_refl).
refine(sender_argument op h x ev bs site args p ls rt Op M Fr Ev At (Site eq_refl) Here Enter _).
exact(located_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(funds_alive_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args p ls rt At Here Enter).
Qed.
End Loss.
End Qz23c1.

Module Qz23c2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz238c Qz238b Qz2275 Qz2349 Qz2388 Qz238f Qz226a Qzd77 Qz1cbe Qzd Qz362 Qz45e Qz136 Qz11e8 Qz24e Qz490 Qz1c07 Qzf57 Qz1e Qze13 Qz11e9 Qz7ca Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qzf Qz15 Qzf85 Qzaf.
Import Qz1e3 Qz2ef Qzb Qz2276 Qz1f5d Qz1eda Qz157f Qz26 Qzd6c Qz1e2 Qz23bf.
Import Qz2272.
Import Qz23c1 Qz2386 Qz9b Qz96.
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


Theorem no_paid_alive input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~paid_alive_failure s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout
(rec & a & site & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Here & At & LiveX & Enter & Run & Addr & Lost).
apply Lost.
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
refine(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Loss.
End Qz23c2.

Module Qz23c3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qzfcf Qzfbf Qz505.
Example single_quote_read_only:arithmetic_read_only (arithmetic_reader 5)(function_body guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma one_range_binding {F}(s t:state 64 F) key sh es q rv:
mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->
exists f d (mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\
w2n d<137438953472 /\w2n d mod 32=0 /\
forall ev cur a b c h i j k l,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
extra.OPT_MMAP(eval s)es=Some[call_value a b c h;call_value i j k l] ->f<>gas_ceiling_word ->
saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c h)+w2n(saturated_operand i j k l)<=w2n cur+w2n d.
Proof.
intros M Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & d & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur a b c h i j k l Fr Ev Cell A Operands Fin;rewrite Args in Operands;injection Operands as ->.
exact(single_range_fits entry z ev cur a b c h i j k l f d M Fr Ev Cell A eq_refl eq_refl Body Fin).
Qed.
End Qz23c3.

Module Qz23c4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Theorem joint_output_fits {F}(s t:state 64 F)ev cur a b c h i j k l fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "s2")=Some(call_value a b c h) ->FLOOKUP(locals s)(strlit "n2")=Some(call_value i j k l) ->
evaluate(function_body guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->saturated_operand i j k l=n2w 0 \/
w2n(saturated_operand a b c h)+w2n(saturated_operand i j k l)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Roof Al Off Size Run Fin.
destruct(one_range_binding _ _ _ _ _ _ _ M Run)as(f & x & m & u & Mm & Dm & Lm & Tail & X & AX & _).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=gas_ceiling_word))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved & q & Read & B & _).
assert(Em:active_child m ev)by(unfold active_child;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:gas_cell m ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(frame_slot 32)=Some saved)in Read;rewrite(frame_slot_read m ev 32 cur Em (scalar_frame_access m ev 32 Mm Fr ltac:(lia)eq_refl) LenM)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Sv:has_word entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(stored_word entry v _ _ _ _ (gas_address_eval entry _ ev 32 Em) W First)))as Cell.
destruct(store_keeps_bindings _ _ _ _ First)as(Lv & Gv).
assert(EvV:active_child v ev)by(unfold active_child;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(one_range_binding _ _ _ _ _ _ _ (mapped_preserved _ entry _ _ First Mm) After)as(g & y & m2 & u2 & Mm2 & D2 & Lm2 & Rest2 & Y & AY & Cover).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest2)as(fin & Second & Last)end.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _) _,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=gas_ceiling_word))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply returned_expression in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as <- <-.
assert(NZ:g<>gas_ceiling_word)by(intro Eq;assert(T:bool_decide(g=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
specialize(Cover ev (cur+x)%w a b c h i j k l Fr EvV Cell Align).
assert(Args:extra.OPT_MMAP(eval v)[Var Local(strlit "s2");Var Local(strlit "n2")]=Some[call_value a b c h;call_value i j k l]).
{ cbn[extra.OPT_MMAP eval];rewrite Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;rewrite Lm,!FLOOKUP_UPDATE;cbn;rewrite Off,Size;reflexivity. }
destruct(Cover Args NZ)as[Z|H];[now left|right];rewrite Add in H;unfold word_add;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz23c4.

Module Qz23c5.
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
Import panLang.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_base_expr : exp 64:=Op Add [Const(n2w 375);Panop Mul [Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qz11 Qz1d7 Qz128 Qzfbd Qzfb0 Qza1 Qz23c4 Qzd9f.
Definition charge_memory_quote tail:=DecCall(strlit "need")One(strlit "add_sat")
[Var Local(strlit "access_cost");RField 0(Var Local(strlit "x"))]
(Seq(discard "charge_gas"[Var Local(strlit "need")])tail).
Theorem paid_memory_quote {F}(s t:state 64 F)ev gas access fee delta tail rv:
code s=guest_table ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
has_word s(strlit "access_cost")access ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(charge_memory_quote tail,s)=(Some(panSem.Return rv),t) ->
fee<>gas_ceiling_word /\exists after:word 64,w2n after+w2n access+w2n fee=w2n gas.
Proof.
intros C Ev Gas Budget X Q Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Add & Tail & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,Q in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(sat_lower entry mid access v eq_refl Add)as(need & -> & _).
pose proof(@read_only_sound F (fun _=>false)ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:has_word u(strlit "need")need)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Tail)as(args & sub & lx & rt & ret & paid & Arg & Lookup & Pay & Rest).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as <-.
assert(Cu:code u=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add) C)).
rewrite Cu,literal_charge_lookup in Lookup;injection Lookup as <- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(charge_balance_read _ _ _ Pay)as(e & before & Active & Read & Old).
assert(Eu:active_child pay ev)by(unfold active_child;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold active_child in Eu;rewrite Eu in Active;injection Active as <-.
unfold gas_cell in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as <-.
destruct(charge_gas_debit pay paid ev gas need ret Eu eq_refl Read Pay)as(after & Cell & Debit).
assert(NZ:ValWord need<>ValWord gas_ceiling_word)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(nonsaturated_add_extent entry mid access fee (ValWord need) eq_refl eq_refl Add NZ)as(sum & Eq & Total);injection Eq as <-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|exists after;lia].
Qed.
End Qz23c5.

Module Qz23c6.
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
Import panLang.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_base_expr : exp 64:=Op Add [Const(n2w 375);Panop Mul [Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qz11 Qz1d7 Qz128 Qzfbd Qzfb0 Qz23c4 Qzd9f.
Import Qz23c5 Qz251 Qz136 Qz314 Qze97 Qza1 Qz133.
Lemma paid_access_memory {F}(s t:state 64 F) ev gas fee delta tail rv:
code s=guest_table ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(access_region tail,s)=(Some(panSem.Return rv),t) ->
fee<>gas_ceiling_word /\w2n fee+100<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init & last & [= <-] & Run & ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in *.
destruct(seq_return_after _ _ _ _ _ (Qz137.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros e H;discriminate H) switch_access eq_refl) Run)as(after & Step & Next).
assert(Data:=@read_only_sound F (fun _=>false)ltac:(intros f Bad;discriminate Bad)switch_access eq_refl first after _ C Step).
assert(Ea:active_child after ev)by(unfold active_child;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:gas_cell after ev 64=panSem.Word gas)by(unfold gas_cell;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(frame_slot_sound(strlit "x")switch_access eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step) C)).
assert(Access:exists a,has_word after(strlit "access_cost")a /\100<=w2n a).
{ rewrite (evaluate_eqn switch_access)in Step;unfold switch_access at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]| |]|];try discriminate Step;destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[injection Step as <-|discriminate Step].
exists(n2w 3000);split;[unfold has_word;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|change(100<=3000);lia].
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as <-;exists(n2w 100);split;[unfold first,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]. }
destruct Access as(a & A & Floor);destruct(paid_memory_quote after last ev gas a fee delta tail rv Ca Ea Ga Small A Xa Next)as(Fin & bal & Total);split;[exact Fin|lia].
Qed.
End Qz23c6.

Module Qz23c7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.

Import Qzfd1 Qzfd0 Qzfcc Qzfbf Qzfcf.
Import Qzfd3 Qzfd2.
Definition paid_memory_step (cur fee delta:word 64)(gas:N):=let extent:=w2n cur+w2n delta in
memory_price_words(extent/32)+(gas-w2n fee)<=200000000 /\extent<=10215424.
Lemma paid_memory_from_prices cur fee delta gas:
w2n cur mod 32=0 ->w2n delta mod 32=0 ->
memory_price_words((w2n cur+w2n delta)/32)=memory_price_words(w2n cur/32)+w2n fee ->
memory_price_words(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->paid_memory_step cur fee delta gas.
Proof.
intros Al D Price Budget Paid;unfold paid_memory_step.
assert(B:memory_price_words((w2n cur+w2n delta)/32)<=200000000)by lia.
pose proof(memory_price_inverse _ _ B)as Words;rewrite block_memory_words_checked in Words.
assert(A:(w2n cur+w2n delta)mod 32=0)by(rewrite N.add_mod by discriminate;rewrite Al,D;reflexivity).
pose proof(N.div_mod(w2n cur+w2n delta)32 ltac:(discriminate));split;lia.
Qed.
End Qz23c7.

Module Qz23c8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Import Qzfd4 Qzfd2 Qzfd0 Qz23c7.
Theorem paid_joint_memory {F}(s t:state 64 F)ev cur fee delta gas:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(function_body guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
memory_price_words(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->paid_memory_step cur fee delta gas.
Proof.
intros M Fr Ev Len Roof Al Run Budget Paid.
assert(Fin:fee<>gas_ceiling_word)by(intro E;subst fee;change(w2n gas_ceiling_word)with 18446744073709551615 in Paid;lia).
destruct(bound_marginal_quote _ _ _ _ _ _ _ M Run)as(f & x & m & u & Mm & Dm & Lm & Tail & X & AX & FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=gas_ceiling_word))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved & q & Read & B & _).
assert(Em:active_child m ev)by(unfold active_child;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:gas_cell m ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(frame_slot 32)=Some saved)in Read;rewrite(frame_slot_read m ev 32 cur Em (scalar_frame_access m ev 32 Mm Fr ltac:(lia)eq_refl) LenM)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Sv:has_word entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(stored_word entry v _ _ _ _ (gas_address_eval entry _ ev 32 Em) W First)))as Cell.
destruct(store_keeps_bindings _ _ _ _ First)as(Lv & Gv).
assert(EvV:active_child v ev)by(unfold active_child;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(bound_marginal_quote _ _ _ _ _ _ _ (mapped_preserved _ entry _ _ First Mm) After)as(g & y & m2 & u2 & Mm2 & D2 & Lm2 & Rest2 & Y & AY & SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest2)as(fin & Second & Last)end.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _) _,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=gas_ceiling_word))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply returned_expression in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as <- <-.
assert(NZ:g<>gas_ceiling_word)by(intro Eq;assert(T:bool_decide(g=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>gas_ceiling_word)by(intro Eq;assert(T:bool_decide(f=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px & Fx).
destruct(SecondPrice ev (cur+x)%w Fr EvV Cell Align NZ)as(Py & Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
apply(paid_memory_from_prices cur (f+g)%w(x+y)%w gas Al Axy);try assumption.
rewrite Add in Py;rewrite Dsum,Fsum,N.add_assoc,Py,Px;lia.
Qed.

Import Qz23c4.
End Qz23c8.

Module Qz23c9.
Import Qza0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Import Qz23c4 Qz23c6 Qz251 Qz160 Qz11db Qz985 Qze97 Qzda6 Qz490 Qzf85 Qz1d1 Qzfa Qz27c Qz250 Qz1d0.
Import Qz23c8.
Definition handler_quote_region key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](access_region tail)).




Theorem paid_handler_output {F}(s t:state 64 F)ev gas cur key tail rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(handler_quote_region key tail,s)=(Some(panSem.Return rv),t) ->
exists a b c d i j k l fee delta (u last:state 64 F),
FLOOKUP(locals s)(strlit "out_start")=Some(call_value a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(call_value i j k l) /\
reached (handler_quote_region key tail) s (access_region tail)u /\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(access_region tail,u)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\same_slots [strlit "out_start";strlit "out_size"] s u /\ memory_globals u=memory_globals s /\
w2n fee+100<=w2n gas /\w2n delta<274877906944 /\
(Qzfd0.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z (reached_root (handler_quote_region key tail) s) E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",quad_shape);(strlit "n1",quad_shape);(strlit "s2",quad_shape);(strlit "n2",quad_shape)],(expansion_cost,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(quote_two_size entry z value C Body)as(f & delta & -> & Limit).
pose proof(combined_quote_data entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(warm_lookup_data_frame st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:memory_globals u=memory_globals s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:gas_cell u ev 64=panSem.Word gas)by(unfold gas_cell;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(paid_access_memory u last ev gas f delta tail rv (eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm) Eu Gu Cap Qu Region)as(Fin & Paid).
assert(Slots:same_slots [strlit "out_start";strlit "out_size"] s u)by(intros name [<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qzfd0.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(paid_joint_memory entry z ev cur f delta (w2n gas) M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(joint_output_fits entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End Qz23c9.

Module Qz23ca.
Import Qza0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz962 Qz963 Qz1e5 Qzd Qzf Qz1e Qz136 Qz12c Qz960 Qz1e8 Qz961 Qz490 Qz1e4 Qzd5 Qz9c Qz99 Qzc4 Qzb0 Qz250 Qz12b Qz352 Qz983 Qz1e2 Qz36b Qz2e6 Qz190 Qz1ff Qzb4 Qzb Qz1d0 Qz769 Qz980 Qz981.
Open Scope N_scope.
Lemma operand_pricing_frame {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
binding_reaches s t key f args ->globals t=globals s /\forall off,off<232 ->off<>16 ->gas_cell t ev off=gas_cell s ev off.
Proof.
intros Check M Fm Ev (vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s)) in *;destruct(gas_cell en ev 16)as[sp]eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run)as(G & _ & Other);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply (Other (ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !Qz96.frame_slot_offset in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run)as(G & Mem);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem (ev+n2w off)%w);left;rewrite frame_address by lia;lia.
Qed.
Theorem scanned_pricing_frame {F} fuel p root(start s t:state 64 F) ev ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\globals u=globals s /\
forall off,off<232 ->off<>16 ->gas_cell u ev off=gas_cell s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name) in *;set(rest:=q) in * end.
cbn [scan_message_operands] in Scan;destruct(operand_binding_price f) as[cost|] eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest) as[q consumed] eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call) as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u) in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es) by(exists vs,b,ls,rt,val,z;auto) end.
destruct(operand_pricing_frame s mid _ f _ ev cost Price M Fm Ev Bind)as(G & Keep).
destruct(IH rest mid last q consumed Next (mapped_preserved _ _ _ _ Call M) Fm (eq_trans(f_equal (fun g=>FLOOKUP g(strlit "ev")) G)Ev) At Body)as(u & final & R & Tail & Exit & Gu & Cells).
exists u,final;split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End Qz23ca.

Module Qz23cb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzfab Qz355 Qzf81 Qz1e Qz9d Qzf82 Qz9c Qzc4 Qz136 Qzaf Qz6f Qza1 Qz15 Qz489 Qz2c1 Qz2da Qzf83.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzfad Qzb Qzd Qz99 Qz197 Qz12c Qz36b Qz190 Qz12b Qzda6 Qz3ab Qz554 Qzfaa Qzf0e Qzf.
Local Opaque evaluate.
Import Qzfae Qz314 Qzda6 Qz257 Qz37d Qz2c1 Qzf0e Qzd9f Qz423 Qzc7 Qz1205.
Theorem returned_expansion_length {F}(s t:state 64 F)ev len delta rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word len ->
has_word s(strlit "expand_by")delta ->evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev 32=panSem.Word(len+delta)%w.
Proof.
intros M Fr Ev L D Run;rewrite expansion_split in Run.
assert(G:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(delta=n2w 0)then n2w 1 else n2w 0)))by(cbn[expand_quantity eval];rewrite D;reflexivity).
destruct(guarded_returns s t _ (panLang.Return(panLang.Const(n2w 0))) expansion_decls rv eq_refl Run)as(w & Test & Path);rewrite G in Test;injection Test as <-.
destruct(bool_decide(delta=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst delta;rewrite(proj1 WORD_ADD_0).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Path.
apply return_zero_state in Path;subst t;exact L.
- change(evaluate(expansion_decls,s)=(Some(panSem.Return rv),t))in Path;unfold expansion_decls in Path.
destruct(returned_decl _ _ _ _ _ _ _ Path)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 len Ev (scalar_frame_access s ev 32 M Fr ltac:(lia)eq_refl) L)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cs:=st)in R3 end.
assert(CL:has_word cs(strlit "len")len)by(apply bind_other;[discriminate|apply bind_same]).
assert(CD:has_word cs(strlit "expand_by")delta)by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact D]]).
change(eval cs(add_locals "len" "expand_by")=Some v3)in R3;rewrite(add_locals_eval _ _ _ _ _ CL CD)in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?st)=_=>set(entry:=st)in B3 end.
assert(New:has_word entry(strlit "nlen")(len+delta)%w)by apply bind_same.
unfold capacity_body,expansion_tail in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(v & Grow & Tail).
destruct(returning_sequence (dynamic_clear clear_address expand_quantity) _ _ _ _ eq_refl Tail)as(z & Clear & End).
destruct(return_after_store _ _ _ _ _ _ End)as(final & Put & Ret);apply return_zero_state in Ret;subst u3.
assert(NE:has_word z(strlit "nlen")(len+delta)%w).
{ unfold has_word;rewrite(frame_slot_sound(strlit "nlen")(dynamic_clear clear_address expand_quantity) eq_refl v z None Clear Logic.I),(frame_slot_sound(strlit "nlen")(If expansion_cond growth_arm panLang.Skip) eq_refl entry v None Grow Logic.I);exact New. }
pose proof(run_keeps_key (strlit "ev") leaves_active (proj1 active_writer_table) ((If expansion_cond growth_arm panLang.Skip),entry) (proj1 M) eq_refl _ _ Grow)as Ev1.
pose proof(run_keeps_key (strlit "ev") leaves_active (proj1 active_writer_table) (dynamic_clear clear_address expand_quantity,v) (eq_trans(evaluate_code_invariant _ _ _ _ Grow)(proj1 M)) eq_refl _ _ Clear)as Ev2.
assert(Ez:active_child z ev)by(exact(eq_trans Ev2(eq_trans Ev1 Ev))).
exact(proj1(proj2(stored_word z final _ (Var Local(strlit "nlen")) _ (len+delta)%w (gas_address_eval z _ ev 32 Ez) NE Put))).
Qed.
End Qz23cb.

Module Qz23cc.
Import Qza0.
Import Qzdaa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Import Qz23c4 Qz23c6 Qz251 Qz160 Qz11db Qz985 Qze97 Qz490 Qzf85 Qz1d1 Qzfa Qz27c.
Import Qz23c9 Qz1adf Qz2e3 Qz24e Qz1d0 Qz4a6 Qz258 Qz2da Qz256 ProtectedGlobal Qz795 Qz79b Qz1e3 Qz2ef Qz37d Qz257 Qzda6 Qzb4.
Import Qz23ca Qz963 Qz986.
Import Qz23cb Qzfb3 Qz2d4 Qzf72 Qzfaa Qzd9 Qzef5 Qz1db.
Definition paid_expand_mark(p:prog 64):=match p with
| Seq (panLang.Call _ f _) _ => bool_decide(f=strlit "extend_memory")
| _ => false end.
Definition paid_expand_keys:=[strlit "x";strlit "out_start";strlit "out_size"].
Definition paid_access_code op:=access_region(after_access(function_body(opcode_decl op))).
Definition after_paid_expansion op:=match prefix_target paid_expand_mark paid_expand_keys(paid_access_code op)with
| Some(Seq _ tail)=>tail | _=>panLang.Skip end.
Lemma paid_expansion_path op:op=244 \/op=250 ->
prefix_target paid_expand_mark paid_expand_keys(paid_access_code op)=Some(Seq(discard "extend_memory"[quote_arg])(after_paid_expansion op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem paid_expansion_binding {F} op (s t:state 64 F) rv fee delta:
(op=244 \/op=250) ->code s=guest_table ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(paid_access_code op,s)=(Some(panSem.Return rv),t) ->
exists caller en closed next last result,
reached(paid_access_code op)s (Seq(discard "extend_memory"[quote_arg])(after_paid_expansion op))caller /\
same_slots paid_expand_keys s caller /\reached(paid_access_code op)s expand_body en /\
has_word en(strlit "expand_by")delta /\evaluate(expand_body,en)=(Some(panSem.Return result),closed) /\
reached(paid_access_code op)s(after_paid_expansion op)next /\memory_globals next=memory_globals closed /\
locals next=locals caller /\ evaluate(after_paid_expansion op,next)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\(exists finish,evaluate(before_mark paid_expand_mark(paid_access_code op),s)=(None,finish) /\memory_globals finish=memory_globals en).
Proof.
intros Op C Qu Run.
destruct(checked_prefix_path _ _ _ _ (paid_expansion_path op Op) _ _ _ _ _ (reached_root _ s) Run)as(caller & endc & Path & At & Slots & Site).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Site)as(z & Z & Exit);rewrite Run in Z;injection Z as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(finish & Prefix & Data).
destruct(call_then_return _ _ _ _ _ _ Site)as(vs & p & ls & rt & result & closed & Args & Look & Body & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots (strlit "x") ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:Qz1d0.entry_call caller(strlit "extend_memory")[quote_arg] p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[quote_arg]=Some vs)in Args;unfold quote_arg,quote_key in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Cc:code caller=guest_table)by(now rewrite(reached_code _ _ _ _ At)).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|exists finish;split;[exact Prefix|exact Data]]]]]].
Qed.
End Qz23cc.

Module Qz23cd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz2256 Qz1d8a Qz233d Qz2332 Qz2273 Qz2272 Qz21e2 Qz2255 Qz1cbe Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qz1c07 Qz1cc2 Qz1cc0 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz4a8 Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qzf Qz1e2 Qzaf.
Import Qz233e Qz157f Qz23cc.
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
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Theorem paid_cut_watch (e y:state 64 F) f0 r mark:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(mark=sender_site \/mark=paid_expand_mark) ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
preserves_invocation(before_mark funds_mark(function_body f0))e Inv site f args) ->
Inv e ->evaluate(before_mark mark (before_mark funds_mark(function_body f0)),e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Kind M Cut Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(checked_record_special o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ no_getter extra launch_store r _ _ M _ _).
- destruct Kind as[->| ->];destruct Cut as[->| ->];vm_compute;reflexivity.
- intros f B;unfold no_getter in B;apply andb_true_iff in B as[B Ne].
unfold call_bnd,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros q f args Name Call x0 p0 ls0 rt0 rr last R0.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ (reached_root _ e) R0 Call)as(site & Full & Here).
assert(W:preserves_invocation (before_mark funds_mark(function_body f0)) e Inv site f args).
2:{ exact(W x0 p0 ls0 rt0 rr last Full). }
destruct Name as[Wr|Ext].
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At (Ix & W) En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1cc2.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite <-(W i I);unfold gas_cell;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;congruence.
Qed.
End Prefix.
End Qz23cd.

Module Qz23ce.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qz505 Qz1ff Qz21df Qz21e0 Qz1d8a Qz21e2 Qz2255 Qz1c24 Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz9c Qz2da Qz24e Qzd9f Qzfc5 Qz1c07 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz23cc Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qz279 Qzf Qz4c5 Qz1e2 Qzaf Qzb4.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Definition before_expansion p:=before_mark paid_expand_mark(started_prefix p).
Definition length_writers:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of"].
Definition length_bnd f:=setup_reader f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||member_name length_writers f.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Lemma length_store (x z:state 64 F) dst val r:
slot_write[72;184]dst val=true ->active_child x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

unfold gas_cell;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Inv:=(fun x=>Live x /\gas_cell x ev 32=gas_cell o ev 32).

Lemma length_step_extra (e y:state 64 F) code r (extra:mlstring->bool):
checked_extra_effects launch_store(effect_function (fun f=>length_bnd f ||extra f) 5)code=true ->
mapped e ->
(forall site f args,(member_name length_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation code e Inv site f args) ->
Inv e ->evaluate(code,e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Check M Writers Ie Run Flow.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact W. }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 (fun f=>length_bnd f ||extra f) _ M 5)M launch_store _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:(f=strlit "stack_pop" \/f=strlit "charge_gas") ->gas_cell z ev 32=gas_cell o ev 32).
{ intros [->| ->];rewrite <-W.
- pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r0 Mx Fr Ev Body Fl 32 (or_intror(or_introl eq_refl))).
- exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r0 ltac:(vm_compute;reflexivity)Mx Ev Enter Body 32 (or_intror(or_introl eq_refl))). }
apply orb_true_iff in B as[B|Ex].
2:{ exact(Writers site f args(or_intror Ex)Here x p ls rt r0 z At Full Enter Body Fl). }
unfold length_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split;[split|apply Step;tauto].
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
apply(T0 x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split;[split|apply Step;tauto].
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
2:{ rewrite <-W;unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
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
+ exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At (Ix & W0) Body Fl;destruct q;try discriminate Sp.
split.
2:{ rewrite <-W0.
exact(length_store x z _ _ r0 Sp (proj1(proj1(proj1(proj2(proj1(proj1 Ix)))))) Body Fl). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Lemma length_step (e y:state 64 F) f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name length_writers f=true ->calls_here site f args ->
preserves_invocation(before_expansion(function_body f0))e Inv site f args) ->
Inv e ->evaluate(before_expansion(function_body f0),e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Kind M Writers.
refine(length_step_extra e y _ r (fun _=>false) _ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros site f args [W|E];[exact(Writers site f args W)|discriminate].
Qed.
End Prefix.
End Qz23ce.

Module Qz23cf.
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
Import panLang.
Import Qzd9 Qz167 Qz12c Qzd Qzb Qz166 Qzc4 Qzd9f Qz314 Qz128 Qz137 Qz1d7 Qzb0 Qzfbd Qzfb0 Qza1 Qzf Qz99 Qz251 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The exact access and value surcharges are immaterial. A successful
   charge bounds each summand of the saturating addition. *)
Theorem paid_call_need {F}(s t:state 64 F)ev gas fee delta tail rv:
code s=guest_table ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(need_call tail,s)=(Some(panSem.Return rv),t) ->
fee<>gas_ceiling_word /\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Budget Q Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Add & Tail & End).
cbn[extra.OPT_MMAP eval fee_local]in Args;rewrite Q in Args.
destruct(FLOOKUP(locals s)(strlit "access_cost"))as[[[a]| |]|]in Args;
destruct(FLOOKUP(locals s)(strlit "transfer_cost"))as[[[b]| |]|]in Args;try discriminate Args.
change(Some[ValWord(a+(b+n2w 0))%w;ValWord fee]=Some vs)in Args.
set(access:=(a+(b+n2w 0))%w)in *;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(sat_lower entry mid access v eq_refl Add)as(need & -> & _).
pose proof(@read_only_sound F (fun _=>false)ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:has_word u(strlit "need")need)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Tail)as(args & sub & lx & rt & ret & paid & Arg & Lookup & Pay & Rest).
cbn[fee_local extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as <-.
assert(Cu:code u=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add) C)).
rewrite Cu,literal_charge_lookup in Lookup;injection Lookup as <- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(charge_balance_read _ _ _ Pay)as(e & before & Active & Read & Old).
assert(Eu:active_child pay ev)by(unfold active_child;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold active_child in Eu;rewrite Eu in Active;injection Active as <-.
unfold gas_cell in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as <-.
destruct(charge_gas_debit pay paid ev gas need ret Eu eq_refl Read Pay)as(after & Cell & Debit).
assert(NZ:ValWord need<>ValWord gas_ceiling_word)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(nonsaturated_add_extent entry mid access fee (ValWord need) eq_refl eq_refl Add NZ)as(sum & Eq & Total);injection Eq as <-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|lia].
Qed.

Definition switch_transfer:=If (Cmp Equal (fee_local "vz") (panLang.Const(n2w 0)))
(Assign Local (strlit "transfer_cost") (panLang.Const(n2w 11300))) panLang.Skip.
Definition paid_access_region (cc:bool) tail:=
Dec (strlit "access_cost") One (panLang.Const(n2w 100)) (Seq switch_access
(if cc then DecCall (strlit "vz") One (strlit "u256_is_zero") [fee_local "value"] (fee_region tail)
else fee_region tail)).
Lemma paid_transfer_memory {F}(s t:state 64 F) ev gas fee delta tail rv:
code s=guest_table ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(fee_region tail,s)=(Some(panSem.Return rv),t) ->
fee<>gas_ceiling_word /\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init & last & [= <-] & Run & ->).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in *.
destruct(seq_return_after _ _ _ _ _ (Qz137.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros e H;discriminate H) switch_transfer eq_refl) Run)as(after & Step & Next).
assert(Data:=@read_only_sound F (fun _=>false)ltac:(intros f Bad;discriminate Bad)switch_transfer eq_refl first after _ C Step).
assert(Ea:active_child after ev)by(unfold active_child;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:gas_cell after ev 64=panSem.Word gas)by(unfold gas_cell;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(frame_slot_sound(strlit "x")switch_transfer eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step) C)).
exact(paid_call_need after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.

Lemma paid_call_memory {F} cc(s t:state 64 F) ev gas fee delta tail rv:
code s=guest_table ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(paid_access_region cc tail,s)=(Some(panSem.Return rv),t) ->
fee<>gas_ceiling_word /\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init & last & [= <-] & Run & ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in *.
destruct(seq_return_after _ _ _ _ _ (Qz137.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros e H;discriminate H) switch_access eq_refl) Run)as(after & Step & Next).
assert(Data:=@read_only_sound F (fun _=>false)ltac:(intros f Bad;discriminate Bad)switch_access eq_refl first after _ C Step).
assert(Ea:active_child after ev)by(unfold active_child;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:gas_cell after ev 64=panSem.Word gas)by(unfold gas_cell;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(frame_slot_sound(strlit "x")switch_access eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step) C)).
destruct cc.
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Next)as(vs & pc & ls & sh & v & mid & fin & Args & L & Body & Tail & End).
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Ca,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@read_only_sound F (fun _=>false)
ltac:(intros f Bad;discriminate Bad)(function_body guestFn_u256_is_zero)eq_refl st mid _ Ca Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
refine(paid_transfer_memory u fin ev gas fee delta tail rv (eq_trans(evaluate_code_invariant _ _ _ _ Body)Ca) _ _ Small _ Tail).
+ unfold active_child;rewrite(f_equal snd D:globals u=globals after);exact Ea.
+ unfold gas_cell;rewrite(f_equal fst D:memory u=memory after);exact Ga.
+ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Xa.
- exact(paid_transfer_memory after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
End Qz23cf.

Module Qz23d0.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d0 Qz1d1 Qz509 Qz34e Qz248 Qzf Qzd Qz3bc Qz459.
Import words.
Import Qz23cc Qz24e Qz2e3 Qz2090 Qz2da Qz1e3 Qz1db Qz490 Qz279 Qzfa Qza1.
Local Opaque evaluate guest_table guestAst.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_sequence_spine b
|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f &&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.

Open Scope N_scope.
Import ListNotations.
Definition expansion_bad:=Eval vm_compute in grow_bad paid_expand_mark [] 20.
Definition expansion_safe f:=negb(member_name expansion_bad f).
Example expansion_closed:forallb(excluded_entry paid_expand_mark expansion_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example expansion_path_checked op:(op=244 \/op=250) ->
checked_sequence_spine paid_expand_mark expansion_safe(function_body(opcode_decl op))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Fixpoint expansion_first(p:prog 64):bool:=
if started_mark p then false else
if paid_expand_mark p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_first b|_=>false end.

Lemma nested_expansion_cut p:expansion_first p=true ->
before_mark paid_expand_mark(started_prefix p)=before_mark paid_expand_mark p.
Proof.
unfold started_prefix.
induction p;cbn [expansion_first before_mark started_mark paid_expand_mark];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark paid_expand_mark];try (intro H;now rewrite IHp2).
destruct(bool_decide _);[reflexivity|intro H;now rewrite IHp2].
- destruct(bool_decide _);[discriminate|cbn[before_mark paid_expand_mark];intro H;now rewrite IHp].
Qed.

Lemma expansion_snapshot {F} op(h site:state 64 F) q:
(op=244 \/op=250) ->code h=guest_table ->
reached(function_body(opcode_decl op))h q site ->paid_expand_mark q=true ->
exists z,evaluate(before_mark paid_expand_mark(started_prefix(function_body(opcode_decl op))),h)=(None,z) /\
memory_globals z=memory_globals site.
Proof.
intros Op C R Mark.
pose proof(sequence_spine_path _ _ expansion_closed _ (expansion_path_checked op Op) h site q C R Mark)as Path.
rewrite nested_expansion_cut;[exact(before_mark_state _ _ _ _ _ Path)|destruct Op as[->| ->];reflexivity].
Qed.

Lemma expansion_at_paid {F} op(h site paid finish en:state 64 F) q:
(op=244 \/op=250) ->code h=guest_table ->
reached(function_body(opcode_decl op))h (paid_access_code op) paid ->
reached(paid_access_code op)paid q site ->paid_expand_mark q=true ->
evaluate(before_mark paid_expand_mark(paid_access_code op),paid)=(None,finish) ->
memory_globals finish=memory_globals en ->
exists z,evaluate(before_mark paid_expand_mark(started_prefix(function_body(opcode_decl op))),h)=(None,z) /\
memory_globals z=memory_globals en.
Proof.
intros Op C R At Mark Run Data.
assert(Check:checked_sequence_spine paid_expand_mark expansion_safe(paid_access_code op)=true)
by(destruct Op as[->| ->];reflexivity).
pose proof(sequence_spine_path _ _ expansion_closed _ Check paid site q
(eq_trans(reached_code _ _ _ _ R)C) At Mark)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Body & Eq).
rewrite Run in Body;injection Body as <-.
destruct(expansion_snapshot op h site q Op C (reached_trans _ _ _ _ _ _ R At) Mark)as(t & E & D).
exists t;exact(conj E(eq_trans D(eq_trans(eq_sym Eq)Data))).
Qed.
End Qz23d0.

Module Qz23d1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz23cf Qz23d0 Qz2e3 Qzd9 Qzdaa Qzef5 Qzd Qzb Qzfaa Qz24e Qz490 Qzfb3 Qz11 Qz1d1 Qz23cc Qzfcd Qz1d0 Qza0 Qza1 Qz1db Qzf Qz251.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque guest_table evaluate.
Local Opaque endpoint_pricing.
Definition transfer_access_code op:=paid_access_region (op=?242) (after_access(function_body(opcode_decl op))).
Definition after_transfer_expansion op:=match prefix_target paid_expand_mark paid_expand_keys(transfer_access_code op)with
| Some(Seq _ tail)=>tail | _=>panLang.Skip end.
Lemma transfer_expansion_path op:op=241 \/op=242 ->
prefix_target paid_expand_mark paid_expand_keys(transfer_access_code op)=Some(Seq(discard "extend_memory"[quote_arg])(after_transfer_expansion op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem transfer_expansion_binding {F} op (s t:state 64 F) rv fee delta:
(op=241 \/op=242) ->code s=guest_table ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(transfer_access_code op,s)=(Some(panSem.Return rv),t) ->
exists caller en closed next last result,
reached(transfer_access_code op)s (Seq(discard "extend_memory"[quote_arg])(after_transfer_expansion op))caller /\
same_slots paid_expand_keys s caller /\reached(transfer_access_code op)s expand_body en /\
has_word en(strlit "expand_by")delta /\evaluate(expand_body,en)=(Some(panSem.Return result),closed) /\
reached(transfer_access_code op)s(after_transfer_expansion op)next /\memory_globals next=memory_globals closed /\
locals next=locals caller /\ evaluate(after_transfer_expansion op,next)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\memory_globals caller=memory_globals en.
Proof.
intros Op C Qu Run.
destruct(checked_prefix_path _ _ _ _ (transfer_expansion_path op Op) _ _ _ _ _ (reached_root _ s) Run)as(caller & endc & Path & At & Slots & Site).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Site)as(z & Z & Exit);rewrite Run in Z;injection Z as <-.
destruct(call_then_return _ _ _ _ _ _ Site)as(vs & p & ls & rt & result & closed & Args & Look & Body & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots (strlit "x") ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:Qz1d0.entry_call caller(strlit "extend_memory")[quote_arg] p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[quote_arg]=Some vs)in Args;unfold quote_arg,quote_key in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Cc:code caller=guest_table)by(now rewrite(reached_code _ _ _ _ At)).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|reflexivity]]]]].
Qed.

Lemma transfer_expansion_snapshot {F} op(h site:state 64 F) q:
(op=241 \/op=242) ->code h=guest_table ->
reached(function_body(opcode_decl op))h q site ->paid_expand_mark q=true ->
exists z,evaluate(before_mark paid_expand_mark(function_body(opcode_decl op)),h)=(None,z) /\
memory_globals z=memory_globals site.
Proof.
intros Op C R Mark.
assert(Check:checked_sequence_spine paid_expand_mark expansion_safe(function_body(opcode_decl op))=true)
by(destruct Op as[->| ->];vm_compute;reflexivity).
exact(before_mark_state _ _ _ _ _ (sequence_spine_path _ _ expansion_closed _ Check h site q C R Mark)).
Qed.
End Qz23d1.

Module Qz23d2.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qz505 Qz226d Qz23ce Qz2272 Qz23d1 Qz2e3 Qz1832 Qz1cbe Qz12c Qzd Qz136 Qzc4 Qz24e Qzd9f Qz490 Qz1d1 Qz30f Qz1d0 Qz1db Qz1e3 Qzf.
Local Opaque evaluate guest_table guestAst.
Open Scope N_scope.
Import ListNotations.


Fixpoint sender_first (p:prog 64):bool:=
negb(funds_mark p) && (sender_site p ||
match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>sender_first q|_=>false end).

Lemma sender_cut_path {F} target (x:state 64 F) p h:
caller_path sender_site target x p h ->sender_first p=true ->
caller_path sender_site (before_mark funds_mark target) x (before_mark funds_mark p) h.
Proof.
intros Path;induction Path.
- intro;destruct target;try discriminate H;apply at_mark;exact H.
- cbn[sender_first];intro A;eapply after_dec;[reflexivity|exact H0|exact H1|apply IHPath;exact A].
- cbn[sender_first];rewrite H;intro A;apply andb_true_iff in A as[B A];apply negb_true_iff in B.
cbn[before_mark];rewrite B;eapply after_seq;[reflexivity|exact H0|apply IHPath;exact A].
- cbn[sender_first];rewrite H;intro A;eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|apply IHPath;exact A].
Qed.

Definition sender_binding op:=match after_transfer_expansion op with
|Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Definition sender_args op:=match sender_binding op with
|DecCall _ _ _ args _=>args|_=>[] end.
Definition sender_body op:=match sender_binding op with
|DecCall _ _ _ _ q=>q|_=>Skip end.
Definition reservoir_zero:=panLang.Store(gas_addr(strlit "ev")72)(panLang.Const(n2w 0)).
Lemma sender_layout op:(op=241 \/op=242) ->
after_transfer_expansion op=Dec(strlit "reservoir")One(gas_load(strlit "ev")72)
(Seq reservoir_zero (sender_binding op)) /\
sender_binding op=DecCall(strlit "sender")One(strlit "get_account")(sender_args op)(sender_body op) /\
arithmetic_read_only(arithmetic_reader 12)(before_mark funds_mark(sender_body op))=true /\
checked_binding_spine sender_site sender_clear(function_body(opcode_decl op))=true /\
sender_first(function_body(opcode_decl op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma sender_head {F} target(u x:state 64 F) args q:
caller_path funds_mark target u (DecCall(strlit "sender")One(strlit "get_account")args q)x ->
exists b ls rt v z,Qz1d0.entry_call x(strlit "get_account")args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\
caller_path funds_mark target u q(set_var(strlit "sender")v(set_locals(locals x)z)).
Proof. intros P;inversion P;subst;[discriminate|do 5 eexists;split;[eassumption|split;eassumption]]. Qed.

Lemma sender_reservoir {F} target (u next:state 64 F) q ev (rec:word 64):
frame_record ev ->w2n rec+104<=w2n ev ->active_child next ev ->
caller_path funds_mark target u
(Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next ->
exists x,reached (Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next q x /\
caller_path funds_mark target u q x /\gas_cell x ev 32=gas_cell next ev 32.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _ (Seq _ _) _ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(reservoir_zero,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
exact(length_store ev rec Fr Gap st last (gas_addr(strlit "ev")72) (panLang.Const(n2w 0)) None eq_refl Ev E Logic.I)
end.
Qed.

Definition sender_length_frame {F} op(h:state 64 F) ev:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(funds_setup op)h ->sender_site site=true ->
calls_here site(strlit "get_account")args ->
Qz1d0.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
gas_cell z ev 32=gas_cell x ev 32.

Lemma length_to_funds {F} op(h next u:state 64 F) ev (rec:word 64) target:
(op=241 \/op=242) ->code h=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->
sender_length_frame op h ev ->
reached(function_body(opcode_decl op))h(after_transfer_expansion op)next ->
active_child next ev ->caller_path funds_mark target u (after_transfer_expansion op)next ->
gas_cell u ev 32=gas_cell next ev 32.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(sender_layout op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(sender_reservoir _ _ _ _ _ _ Fr Gap Ev Path)as(x & Site & Tail & Len).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(sender_cut_path _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(sender_head _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x (sender_args op) b ls rt val z Cut eq_refl (conj eq_refl eq_refl) Entry Run)as Same.
destruct(before_mark_state _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(reached_code _ _ _ _ At)C)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Pure (set_var(strlit "sender")val(set_locals(locals x)z)) y _ Cz Eval)as Back.
rewrite <-Len,<-Same;unfold gas_cell;now rewrite(f_equal fst (eq_trans(eq_sym Data) Back):memory u=memory z).
Qed.
End Qz23d2.

Module Qz23d3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz24e Qz1cbe Qz23cc.
Open Scope N_scope.
Fixpoint expansion_before_funds(p:prog 64):bool:=
if funds_mark p then false else
if paid_expand_mark p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_before_funds b|_=>false end.

Lemma paid_nested_cut p:expansion_before_funds p=true ->
before_mark paid_expand_mark(before_mark funds_mark p)=before_mark paid_expand_mark p.
Proof.
induction p;cbn [expansion_before_funds before_mark funds_mark paid_expand_mark];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn [before_mark paid_expand_mark];try (intro H;now rewrite IHp2).
all: repeat match goal with |- context[if ?b then _ else _] =>destruct b;cbn [before_mark paid_expand_mark];try discriminate end;
first[reflexivity|intro H;now rewrite IHp2].
- intro H;now rewrite IHp.
Qed.
End Qz23d3.

Module Qz23d4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf76 Qzeec Qz505 Qz1ff Qz21df Qz21e0 Qz2256 Qz1d8a Qz233d Qz2332 Qz2273 Qz2272 Qz21e2 Qz2255 Qz1cbe Qz1bd7 Qz12c Qzd Qzfe5 Qz362 Qzda6 Qz96 Qz136 Qz2da Qz24e Qzfc5 Qz1c07 Qz1cc2 Qz1cc0 Qz487 Qz1cb5 Qz1f40 Qz1c2f Qz1e Qz986 Qz959 Qzeeb Qz2ef Qz4a8 Qz30f Qz1d0 Qz489 Qza1 Qz769 Qz4a1 Qzf Qz1e2 Qzaf.
Import Qz23ce Qz233e Qz157f Qzb4 Qz23cc.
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
Local Abbreviation Inv:=(fun x=>Live x /\gas_cell x ev 32=gas_cell o ev 32).

Lemma paid_length_step (e y:state 64 F) f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name length_writers f=true \/f=strlit "is_account_alive") ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e Inv site f args) ->
Inv e ->evaluate(before_mark paid_expand_mark(before_mark funds_mark(function_body f0)),e)=(r,y) ->launch_flow r ->Inv y.
Proof.
intros Kind M Writers.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & W);split;[exact(T x z E D B Base)|].
unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact W. }

set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")||bool_decide(f=strlit "u256_is_zero")).
refine(length_step_extra o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ r extra _ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros q f args Name Call x p ls rt r0 z At Full En Body Flow.
destruct(reached_cut_call paid_expand_mark _ _ _ _ _ _ _ _ (reached_root _ e) At Call)as(site & R & Here).
destruct Name as[Wr|Ext].
+ exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z R Full En Body Flow).
+ unfold extra in Ext;rewrite !orb_true_iff in Ext;destruct Ext as[[A|C]|Z].
* apply bool_decide_spec in A;exact(Writers site f args(or_intror A)Here x p ls rt r0 z R Full En Body Flow).
* apply bool_decide_spec in C;subst f;destruct Full as(Ix & W);split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z R Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1cc2.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep.
rewrite <-W;unfold gas_cell;apply Keep;intros j J Eq.
apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
* apply bool_decide_spec in Z;subst f.
exact(reader_invocation _ e Inv (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) T0 M site args Here x p ls rt r0 z R Full En Body Flow).
Qed.
End Prefix.
End Qz23d4.

Module Qz23d5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz226d Qz2331 Qz2387 Qz21e3 Qz2275 Qz2349 Qz233e Qz2390 Qz21dc Qz226c Qz2388 Qz2270 Qz233d Qz234a Qz21e1 Qz225a Qz225b Qz226a Qz21e2 Qz1f5d Qzd77 Qz1cbe Qz12c Qzd Qz157f Qzfa6 Qzfa2 Qz13e3 Qz45e Qz136 Qz2da Qz24e Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz487 Qz1f40 Qzf33 Qzf57 Qz1e Qze13 Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qzf85 Qz1e2 Qz2090 Qzaf Qzb4.
Import Qz23cd Qz23d2 Qz2272 Qz17f3 Qz2e3 Qze0d Qz489 Qz986.
Import Qz23d3 Qz483 Qz96 Qz23ce Qz23d4 Qz23cc.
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

Lemma paid_joint input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->target_location s ev msg bs ->(Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec) /\sender_length_frame op h ev /\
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
pose proof(paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark funds_mark(function_body f0))h site x ->
Live ev rec a x ->Qz1d0.entry_call x f args p ls rt ->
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
Live ev rec a y ->Qz1d0.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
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
End Qz23d5.

Module Qz23d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz505 Qz1038 Qz27a Qz12c Qzd Qzb Qz1cbf Qzf7c Qz1cc4 Qz1cc0 Qz8a Qz102a Qz1d0 Qza0 Qza1 Qzf Qz1252.
Import Qz1f60 Qzfce Qz133 Qz15e Qz23b4.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Lemma sat_output_key {F} root(start s t:state 64 F) key name tail a b c d:
code s=guest_table ->
reached root start(DecCall key One(strlit "sat_word")[Var Local name]tail)s ->
FLOOKUP(locals s)name=Some(call_value a b c d) ->
evaluate(DecCall key One(strlit "sat_word")[Var Local name]tail,s)=(None,t) ->
exists en last,reached root start tail en /\memory_globals en=memory_globals s /\
code en=guest_table /\evaluate(tail,en)=(None,last) /\
t=leave_local s last key /\locals en=locals s |+ (key,ValWord(saturated_operand a b c d)).
Proof.
intros C At V Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|] u]eqn:H8;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(tail,_))as[r last]eqn:Rq;injection Run as <- <-.
do 2 eexists;split;[eapply reached_child;[exact At|eapply continuation_run;[exists vs;exact(conj Args(conj L Tick))|exact H8|exact S|exact T]]|].
cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of H8 with evaluate(_,?st)=_=>pose proof(sat_word_result st u a b c d _ eq_refl H8)as Result;
pose proof(@read_only_sound F (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_sat_word)ltac:(vm_compute;reflexivity)st u _ C H8)as Data end.
refine(conj Data(conj (eq_trans(evaluate_code_invariant _ _ _ _ H8) C)(conj Rq (conj eq_refl _)))).
cbn[set_var set_locals locals];now rewrite Result.
Qed.

Lemma transfer_output_formals {F} pay(s:state 64 F)vs pc ls rt off size:
(pay=cc_pay \/pay=call_pay) ->has_word s(strlit "os")off ->has_word s(strlit "osz")size ->
extra.OPT_MMAP(eval s)(call_args(dc_q(dc_q(dc_q(dc_q pay)))))=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(pc,(ls,rt)) ->
pc=function_body guestFn_generic_call /\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply evaluated_argument_at;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply evaluated_argument_at;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
injection Look as <- <- <-;split;[reflexivity|exact(conj A B)].
Qed.

Lemma paid_run_output {F} pay root(start u m:state 64 F) ev a b c d i j k l:
(pay=cc_pay \/ pay=call_pay) ->code u=guest_table ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
FLOOKUP(locals u)(strlit "out_start")=Some(call_value a b c d) ->
FLOOKUP(locals u)(strlit "out_size")=Some(call_value i j k l) ->
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=
w2n(theWord(gas_cell u ev 32))) ->
exists en flag mid,reached root start(function_body guestFn_generic_call)en /\memory_globals en=memory_globals u /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en /\output_fits_call en ev.
Proof.
intros Pay C R Run O Z Fits.
assert(Sh:pay_shape pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in R,Run;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C R Run)as(e1 & l1 & R1 & M1 & C1 & Run1 & -> & Slots1).
rewrite E2 in R1,Run1;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2 & l2 & R2 & M2 & C2 & Run2 & -> & Slots2).
assert(S3:dc_q(dc_q pay)=DecCall(strlit "os")One(strlit "sat_word")[Var Local(strlit "out_start")](dc_q(dc_q(dc_q pay))))by(destruct Pay as[->| ->];reflexivity).
assert(S4:dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")One(strlit "sat_word")[Var Local(strlit "out_size")](dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Pay as[->| ->];reflexivity).
rewrite S3 in R2,Run2.
destruct(sat_output_key _ _ _ _ _ _ _ a b c d C2 R2 ltac:(rewrite Slots2,Slots1 by discriminate;exact O) Run2)
as(e3 & l3 & R3 & M3 & C3 & Run3 & -> & L3).
rewrite S4 in R3,Run3.
destruct(sat_output_key _ _ _ _ _ _ _ i j k l C3 R3 ltac:(rewrite L3,FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Z) Run3)
as(e4 & l4 & R4 & M4 & C4 & Run4 & -> & L4).
rewrite E5 in R4,Run4.
destruct(acall_none _ _ _ e4 l4 Run4)as(p & ls & rt & flag & mid & Entry & Body & ->).
pose proof Entry as(vs & Args & Look & _);rewrite C4 in Look.
assert(Os:has_word e4(strlit "os")(saturated_operand a b c d))by(unfold has_word;rewrite L4,L3,!FLOOKUP_UPDATE;reflexivity).
assert(Oz:has_word e4(strlit "osz")(saturated_operand i j k l))by(unfold has_word;rewrite L4,FLOOKUP_UPDATE;reflexivity).
destruct(transfer_output_formals pay e4 vs p ls rt _ _ Pay Os Oz Args Look)as(-> & Off & Size).
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(memory_globals e4=memory_globals u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
{ pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some from_target \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(generic_address_actuals _ _ _ _ _ _ A3 A4 Eval L)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold has_word in LocalTo;rewrite L4,L3,!FLOOKUP_UPDATE in LocalTo;rewrite Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold gas_cell;rewrite <-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold has_word;rewrite L4,L3,!FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Mm. }
eexists _,_;refine(conj Off(conj Size _)).
rewrite M3,M2,M1 in M4.
change(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n(theWord(gas_cell e4 ev 32))).
unfold gas_cell;rewrite(f_equal fst M4:memory e4=memory u);exact Fits.
}

rewrite !leave_local_key by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.

Definition paid_output_ready {F}(u:state 64 F) ev:Prop:=
exists a b c d i j k l,
FLOOKUP(locals u)(strlit "out_start")=Some(call_value a b c d) /\
FLOOKUP(locals u)(strlit "out_size")=Some(call_value i j k l) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=
w2n(theWord(gas_cell u ev 32))).

(* Choose the entry once so the output and address witnesses coincide. *)
Lemma paid_run_with_output {F} pay root(start u m:state 64 F) ev:
(pay=cc_pay \/ pay=call_pay) ->code u=guest_table ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(function_body guestFn_generic_call)en /\memory_globals en=memory_globals u /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en /\
(paid_output_ready u ev ->output_fits_call en ev).
Proof.
intros Pay C R Run;destruct(classic(paid_output_ready u ev))as[(a & b & c & d & i & j & k & l & O & Z & Fits)|Bad].
- destruct(paid_run_output pay root start u m ev a b c d i j k l Pay C R Run O Z Fits)
as(en & flag & mid & A & B & G & D & E & H & Fout).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun _=>Fout))))))).
- destruct(paid_run pay root start u m Pay C R Run)as(en & flag & mid & A & B & G & D & E & H).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun X=>False_rect _ (Bad X)))))))).
Qed.
End Qz23d6.

Module Qz23d7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz23cf Qz15e Qz12c Qzd Qz11db Qze97 Qz136 Qzd9f Qz160 Qz23c4 Qz1d1 Qz1e Qz985 Qz133 Qzb0 Qz23c8 Qzfd0 Qzfcd Qzfb2 Qz1d0 Qza0 Qza1 Qzfce Qzf Qz250.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque guest_table evaluate.
Local Opaque endpoint_pricing.
Definition transfer_quote_region cc key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](paid_access_region cc tail)).
Theorem transfer_handler_output {F} cc(s t:state 64 F)ev gas cur key tail rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(transfer_quote_region cc key tail,s)=(Some(panSem.Return rv),t) ->
exists a b c d i j k l fee delta (u last:state 64 F),
FLOOKUP(locals s)(strlit "out_start")=Some(call_value a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(call_value i j k l) /\
reached (transfer_quote_region cc key tail) s (paid_access_region cc tail)u /\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(paid_access_region cc tail,u)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\same_slots [strlit "out_start";strlit "out_size"] s u /\ memory_globals u=memory_globals s /\
w2n fee<=w2n gas /\w2n delta<274877906944 /\
(Qzfd0.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z (reached_root (transfer_quote_region cc key tail) s) E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",quad_shape);(strlit "n1",quad_shape);(strlit "s2",quad_shape);(strlit "n2",quad_shape)],(expansion_cost,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(quote_two_size entry z value C Body)as(f & delta & -> & Limit).
pose proof(combined_quote_data entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(warm_lookup_data_frame st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:memory_globals u=memory_globals s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:gas_cell u ev 64=panSem.Word gas)by(unfold gas_cell;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(paid_call_memory cc u last ev gas f delta tail rv (eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm) Eu Gu Cap Qu Region)as(Fin & Paid).
assert(Slots:same_slots [strlit "out_start";strlit "out_size"] s u)by(intros name [<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qzfd0.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(paid_joint_memory entry z ev cur f delta (w2n gas) M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(joint_output_fits entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End Qz23d7.

Module Qz23d8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz23cf Qz23d7 Qz167 Qz15e Qz12c Qzd Qz136 Qzd9f Qz490 Qz137 Qz1d1 Qz1e Qz986 Qzb0 Qz1ba Qz2ef Qzfd0 Qzfcd Qz1d0 Qza0 Qza1 Qz1db Qz1e3 Qzfce Qzf Qz963 Qz23ca Qz99 Qz251 Qz12b Qzf85 Qz250 Qzc7.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque guest_table evaluate.
Local Opaque endpoint_pricing.
Definition call_guard:=match operand_suffix 241 with
|Dec _ _ _ (DecCall _ _ _ _ (Seq guard _))=>guard
|_=>panLang.Skip end.
Definition call_to_expr:=match operand_suffix 242 with
|Dec _ _ _ (Dec _ _ e _)=>e
|_=>panLang.Const(n2w 0) end.
Definition paid_quote op:=transfer_quote_region (op=?242) (masked_operand_name op)
(after_access(function_body(opcode_decl op))).
Definition before_paid_quote op:=
if (op=?242) then Dec(strlit "to")One call_to_expr (paid_quote op)
else DecCall(strlit "vz")One(strlit "u256_is_zero")[fee_local "value"]
(Seq call_guard (paid_quote op)).
Example paid_quote_scan op:op=241 \/op=242 ->
scan_message_operands 8 (function_body(opcode_decl op))=
(Dec(strlit "msg")One(frame_slot 112)(before_paid_quote op),7).
Proof. intros[->| ->];reflexivity. Qed.

Lemma before_paid_quote_run {F} op root (start s t:state 64 F) rv:
code s=guest_table ->reached root start (before_paid_quote op)s ->
evaluate(before_paid_quote op,s)=(Some(panSem.Return rv),t) ->
exists u last,reached root start (paid_quote op)u /\
evaluate(paid_quote op,u)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\memory_globals u=memory_globals s.
Proof.
intros C At Run;unfold before_paid_quote in At,Run;destruct(op=?242).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & Body & ->).
destruct(Qz1ba.read_one_scalar _ _ _ Read)as([w] & ->).
exists (set_var(strlit "to")(ValWord w)s),z.
exact(conj(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Read eq_refl))(conj Body(conj eq_refl eq_refl))).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Body & Tail & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid At Run Args L Body)as Guard.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@read_only_sound F (fun _=>false)
ltac:(intros f Bad;discriminate Bad)(function_body guestFn_u256_is_zero)eq_refl st mid _ C Body)as D end.
destruct(seq_return_after _ _ _ _ _ (Qz137.all_returns_sound (fun _=>false)(fun _=>False)
ltac:(intros e H;discriminate H) call_guard eq_refl) Tail)as(u & Step & Next).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ Guard(seq_right_run _ _ _ _ Step))(conj Next(conj _ _))).
+ rewrite End;reflexivity.
+ exact(eq_trans (@read_only_sound F (fun _=>false)ltac:(intros f Bad;discriminate Bad)
call_guard eq_refl (set_var(strlit "vz")v(set_locals(locals s)mid)) u _ (eq_trans(evaluate_code_invariant _ _ _ _ Body)C) Step) D).
Qed.

Theorem returning_paid_quote {F} op(s t:state 64 F)ev gas cur rv:
(op=241 \/op=242) ->mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return rv),t) ->
let prog:=function_body(opcode_decl op)in let tail:=after_access prog in
exists (at_quote at_payment last:state 64 F) a b c d i j k l fee delta,
reached prog s (paid_quote op)at_quote /\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(call_value a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(call_value i j k l) /\
reached prog s (paid_access_region (op=?242) tail)at_payment /\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(paid_access_region (op=?242) tail,at_payment)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\same_slots [strlit "out_start";strlit "out_size"] at_quote at_payment /\ active_child at_payment ev /\ gas_cell at_payment ev 32=panSem.Word cur /\
w2n fee<=w2n gas /\w2n delta<274877906944 /\
(Qzfd0.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(scanned_pricing_frame 8 prog prog s s t ev rv _ 7 (paid_quote_scan op Op) M Fr Ev (reached_root _ s) Run)as(v & e & Reach & Body & Eouter & Globals & Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg & z & Read & Exec & DeclEnd).
destruct(Qz1ba.read_one_scalar _ _ _ Read)as([w] & ->).
set(msgst:=set_var(strlit "msg")(ValWord w)v)in *.
assert(Entry:reached prog s (before_paid_quote op)msgst)by(exact(reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ v _ Read eq_refl))).
destruct(before_paid_quote_run op prog s msgst z rv (eq_trans(reached_code _ _ _ _ Entry)(proj1 M)) Entry Exec)
as(u & fin & At & QuoteRun & Close & U).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd U:globals u=globals v),Globals;exact Ev).
assert(Keep:forall i,List.In i [32;64] ->gas_cell u ev i=gas_cell s ev i).
{ intros i [<-|[<-|[]]];unfold gas_cell;rewrite(f_equal fst U:memory u=memory v);apply Cells;lia. }
destruct(transfer_handler_output (op=?242) u fin ev gas cur _ _ rv (path_mapped _ _ _ _ M At) Fr Eu (eq_trans(Keep 64 ltac:(cbn;auto))Gas) Budget (eq_trans(Keep 32 ltac:(cbn;auto))Len) Roof Al QuoteRun)
as(a & b & c & d & i & j & k & l & fee & delta & paid & last & Off & Size & Visit & Quote & Payment & Equote & Slots & Data & Fee & Delta & Capped & Extent).
assert(Lp:gas_cell paid ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:active_child paid ev)by(unfold active_child;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:state_frame t=state_frame last)by(rewrite Eouter,DeclEnd;exact(eq_trans Close Equote)).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj (reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta (conj Capped Extent))))))))))))).
Qed.
End Qz23d8.

Module Qz23d9.
Import Qza0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Import Qz23c4 Qz23c6 Qz251 Qz160 Qz11db Qz985 Qze97 Qz490 Qzf85 Qz1d1 Qzfa Qz27c.
Import Qz23c9 Qz1adf Qz2e3 Qz24e Qz1d0 Qz4a6 Qz258 Qz2da Qz256 ProtectedGlobal Qz795 Qz79b Qz1e3 Qz2ef Qz37d Qz257 Qzda6 Qzb4.
Import Qz23ca Qz963 Qz986.
Definition pricing_after_operands op:=Dec(strlit "msg")One(frame_slot 112)
(handler_quote_region(masked_operand_name op)(after_access(function_body(opcode_decl op)))).
Example scanned_to_quote op:op=244 \/op=250 ->
scan_message_operands 8 (function_body(opcode_decl op))=(pricing_after_operands op,6).
Proof. intros[->| ->];reflexivity. Qed.
Theorem returning_handler_quote {F} op(s t:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return rv),t) ->
let prog:=function_body(opcode_decl op)in let tail:=after_access prog in
exists (at_quote at_payment last:state 64 F) a b c d i j k l fee delta,
reached prog s (handler_quote_region(masked_operand_name op)tail)at_quote /\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(call_value a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(call_value i j k l) /\
reached prog s (access_region tail)at_payment /\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(access_region tail,at_payment)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\same_slots [strlit "out_start";strlit "out_size"] at_quote at_payment /\ active_child at_payment ev /\ gas_cell at_payment ev 32=panSem.Word cur /\
w2n fee+100<=w2n gas /\w2n delta<274877906944 /\
(Qzfd0.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(scanned_pricing_frame 8 prog prog s s t ev rv (pricing_after_operands op) 6 (scanned_to_quote op Op) M Fr Ev (reached_root _ s) Run)as(v & e & Reach & Body & Eouter & Globals & Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg & z & Read & Exec & DeclEnd).
destruct(Qz1ba.read_one_scalar _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in *.
assert(At:reached prog s (handler_quote_region(masked_operand_name op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:active_child u ev)by(unfold active_child;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i [32;64] ->gas_cell u ev i=gas_cell s ev i)by(intros i [<-|[<-|[]]];apply Cells;lia).
destruct(paid_handler_output u z ev gas cur _ _ rv (path_mapped _ _ _ _ M At) Fr Eu (eq_trans(Keep 64 ltac:(cbn;auto))Gas) Budget (eq_trans(Keep 32 ltac:(cbn;auto))Len) Roof Al Exec)
as(a & b & c & d & i & j & k & l & fee & delta & paid & last & Off & Size & Visit & Quote & Payment & Equote & Slots & Data & Fee & Delta & Capped & Extent).
assert(Lp:gas_cell paid ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:active_child paid ev)by(unfold active_child;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:state_frame t=state_frame last)by(rewrite Eouter,DeclEnd;exact Equote).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj (reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta (conj Capped Extent))))))))))))).
Qed.
End Qz23d9.

Module Qz23da.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Import Qz23c4 Qz23c6 Qz251 Qz160 Qz11db Qz985 Qze97 Qz490 Qzf85 Qz1d1 Qzfa Qz27c.
Import Qz23c9 Qz1adf Qz2e3 Qz24e Qz1d0 Qz4a6 Qz258 Qz2da Qz256 ProtectedGlobal Qz795 Qz79b Qz1e3 Qz2ef Qz37d Qz257 Qzda6 Qzb4.
Import Qz23ca Qz963 Qz986.
Import Qz23d9 Qz23cb Qzfb3 Qz2d4 Qzf72 Qzfaa Qzd9 Qzef5 Qz1db.
Import Qz23cc Qzf7c Qzf6b Qz279.
Import Qzf80 Qz505 Qz1e6 Qz9c Qz1dd Qzb0 Qz488 Qza2 Qz30f Qz1e2.
Definition price_prefix op:=before_mark paid_expand_mark(paid_access_code op).
Definition price_leaf(p:prog 64):=arithmetic_read_only(fun _=>false)p ||
match p with Store a e=>slot_write [184] a e|_=>false end.










Definition length_at {F}(s:state 64 F)ev cur:=active_child s ev /\gas_cell s ev 32=panSem.Word cur.
Lemma length_at_data {F}(s t:state 64 F)ev cur:memory_globals t=memory_globals s ->length_at s ev cur ->length_at t ev cur.
Proof. unfold length_at,active_child,gas_cell;intros E;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);auto. Qed.
End Qz23da.

Module Qz23db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy Qz23d8 Qz23d1 Qz15e Qz12c Qzd Qz257 Qzfaa Qz37d Qz136 Qz24e Qzd9f Qz490 Qzfc5 Qz1e Qz2ef Qz23cc Qz23da Qz1d0 Qza0 Qz769 Qz23cb Qz1db Qz1e3 Qzfce Qzf Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.

Lemma paid_output_expanded {F} op(s t:state 64 F) ev rv:
(op=241 \/op=242) ->mapped s ->frame_record ev ->active_child s ev ->
placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark paid_expand_mark(function_body(opcode_decl op)),s)=(None,z) ->
active_child z ev /\gas_cell z ev 32=gas_cell s ev 32) ->
exists next last a b c d i j k l,
reached(function_body(opcode_decl op))s(after_transfer_expansion op)next /\
evaluate(after_transfer_expansion op,next)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\active_child next ev /\
FLOOKUP(locals next)(strlit "out_start")=Some(call_value a b c d) /\
FLOOKUP(locals next)(strlit "out_size")=Some(call_value i j k l) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=
w2n(theWord(gas_cell next ev 32))).
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch.
destruct(copy_cells s ev Buf Arena (Range ev Ev))as(Len & Gas & Cap & Al & Roof).
set(cur:=load_table(memory s)ev 32)in *.
set(gas:=load_table(memory s)ev 64)in *.
destruct(returning_paid_quote op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(q & paid & endc & a & b & c & d & i & j & k & l & fee & delta & At & Off & Size & Pay & X & Body & OuterExit & Args & Ep & Lp & Fee & Limit & Capped & Fits).
destruct(transfer_expansion_binding op paid endc rv fee delta Op (eq_trans(reached_code _ _ _ _ Pay)(proj1 M)) X Body)
as(site & en & closed & next & last & result & Site & Slots & Visit & Arg & Expand & After & Data & Loc & Tail & InnerExit & Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
destruct(transfer_expansion_snapshot op s site _ Op (proj1 M) (reached_trans _ _ _ _ _ _ Pay Site) eq_refl)as(z & Cut & Before).
pose proof(eq_trans Before Snapshot)as View.
destruct(Watch z Cut)as(A & Cell).
destruct(length_at_data z en ev cur (eq_sym View)(conj A (eq_trans Cell Len)))as(Active & L).
assert(Length:gas_cell next ev 32=panSem.Word(cur+delta)%w).
{ unfold gas_cell;rewrite(f_equal fst Data:memory next=memory closed).
exact(returned_expansion_length en closed ev cur delta result (path_mapped _ _ _ _ M Reach) Fr Active L Arg Expand). }
assert(Enext:active_child next ev).
{ unfold active_child;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(run_keeps_key _ _ (proj1 active_writer_table)(expand_body,en) (eq_trans(reached_code _ _ _ _ Reach)(proj1 M)) ltac:(vm_compute;reflexivity) _ _ Expand) Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(call_value a b c d)).
{ rewrite Loc,(Slots (strlit "out_start") ltac:(cbn;auto)),(Args (strlit "out_start") ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(call_value i j k l)).
{ rewrite Loc,(Slots (strlit "out_size") ltac:(cbn;auto)),(Args (strlit "out_size") ltac:(cbn;auto));exact Size. }
pose proof(reached_trans _ _ _ _ _ _ Pay After)as Later.
exists next,last,a,b,c,d,i,j,k,l.
refine(conj Later(conj Tail(conj (eq_trans OuterExit InnerExit)(conj Enext(conj O0(conj Z0 _)))))).
rewrite Length;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qz23db.

Module Qz23dc.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d0 Qz1d1 Qz509 Qz34e Qz248 Qzf Qzd Qz3bc Qz459.
Import words.
Import Qz23cc Qz24e Qz2e3 Qz2090 Qz2da Qz1e3 Qz1db Qz490 Qz279 Qzfa Qza1.
Local Opaque evaluate guest_table guestAst.
Import Qz23d0 Qz23d1 Qz23d6 Qz1cbe Qz15cb Qz15e Qzd9f Qzfce Qza0.
Import Qz23db Qz1e Qz136 Qzfc5 Qzaf BBCopy Qz12c.
Open Scope N_scope.
Import ListNotations.

Definition funds_bad:=Eval vm_compute in grow_bad funds_mark [] 20.
Definition funds_safe f:=negb(member_name funds_bad f).
Example funds_closed:forallb(excluded_entry funds_mark funds_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma path_target_agrees {F} mark keys p target q (s u:state 64 F):
caller_path mark q u p s ->prefix_target mark keys p=Some target ->q=target.
Proof.
intros Path;induction Path.
{ destruct q;cbn[prefix_target];rewrite H;congruence. }
all:cbn[prefix_target];rewrite H.
all:match goal with |-context [if ?c then _ else _]=>destruct c;try discriminate;auto end.
Qed.

Lemma paid_arguments_to_funds {F} op(h next last u:state 64 F) target rv:
(op=241 \/op=242) ->code h=guest_table ->
reached(function_body(opcode_decl op))h(after_transfer_expansion op)next ->
evaluate(after_transfer_expansion op,next)=(Some(panSem.Return rv),last) ->
caller_path funds_mark target u (function_body(opcode_decl op))h ->
same_slots [strlit "out_start";strlit "out_size"] next u /\
caller_path funds_mark target u (after_transfer_expansion op)next.
Proof.
intros Op C R Run Path.
set(keys:=[strlit "out_start";strlit "out_size"]).
assert(Check:checked_sequence_spine funds_mark funds_safe(function_body(opcode_decl op))=true)
by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Cut:exists q,prefix_target funds_mark [] (function_body(opcode_decl op))=Some q /\
prefix_target funds_mark keys (after_transfer_expansion op)=Some q)
by(destruct Op as[->| ->];eexists;split;reflexivity).
destruct Cut as(q & A & B).
pose proof(path_target_agrees _ _ _ _ _ _ _ Path A)as ->.
destruct(checked_prefix_path _ _ _ _ B _ _ _ _ _ R Run)as(x & z & P & At & Slots & E).
assert(Mark:funds_mark q=true)by(clear - P;induction P;auto).
pose proof(sequence_spine_path _ _ funds_closed _ Check h x q C At Mark)as P0.
rewrite(caller_path_deterministic _ _ _ _ _ _ Path P0);auto.
Qed.

Lemma paid_output_at_funds {F} op(s t u:state 64 F) ev rv target:
(op=241 \/op=242) ->mapped s ->frame_record ev ->active_child s ev ->
placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark paid_expand_mark(function_body(opcode_decl op)),s)=(None,z) ->
active_child z ev /\gas_cell z ev 32=gas_cell s ev 32) ->
caller_path funds_mark target u (function_body(opcode_decl op))s ->
(forall next,reached(function_body(opcode_decl op))s(after_transfer_expansion op)next ->
active_child next ev ->caller_path funds_mark target u (after_transfer_expansion op)next ->
gas_cell u ev 32=gas_cell next ev 32) ->
paid_output_ready u ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch Path After.
destruct(paid_output_expanded op s t ev rv Op M Fr Ev Buf Arena Range Run Watch)
as(next & last & a & b & c & d & i & j & k & l & Reach & Tail & Exit & Active & Off & Size & Fits).
destruct(paid_arguments_to_funds op s next last u target rv Op (proj1 M) Reach Tail Path)as(Slots & At).
exists a,b,c,d,i,j,k,l;rewrite(After next Reach Active At).
rewrite(Slots (strlit "out_start") ltac:(cbn;auto)),(Slots (strlit "out_size") ltac:(cbn;auto));auto.
Qed.
End Qz23dc.

Module Qz23dd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz226d Qz2331 Qz2387 Qz21e3 Qz2275 Qz2349 Qz233e Qz2390 Qz21dc Qz226c Qz2388 Qz2270 Qz233d Qz234a Qz21e1 Qz225a Qz225b Qz226a Qz21e2 Qz1f5d Qzd77 Qz1cbe Qz12c Qzd Qz157f Qzfa6 Qzfa2 Qz13e3 Qz45e Qz136 Qz2da Qz24e Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz487 Qz1f40 Qzf33 Qzf57 Qz1e Qze13 Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qzf85 Qz1e2 Qz2090 Qzaf Qzb4.
Import Qz489 Qz96 Qz483.
Import Qz233f Qz1cc6.
Import Qz237a.
Import Qz1cb5 Qz986 Qz1cc7 Qzeeb Qz1bd7 Qz769 Qz2341 Qz2379 Qz1d1 Qz1832 Qz2e3 Qz23bb.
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



Definition early:=before_mark account_mark(creation_prefix false).
Definition early_call f:=(launch_bnd f &&negb(member_name setup_writers f)) ||create_rd f ||
bool_decide(f=strlit "extend_memory").
Lemma early_checked:checked_extra_effects launch_store(effect_function early_call 5)early=true.
Proof. vm_compute;reflexivity. Qed.

Lemma early_joint (start h pre:S) r ev rec:
code start=guest_table ->
reached Qz15.entry_call start
(function_body guestFn_op_create)h ->
mapped h ->state_frame h=state_frame s ->
evaluate(early,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Init Seed.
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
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
refine(checked_record_boundary s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre _ _ (fun _=>false)
_ r early_checked _ Mh _ _ InitH Run Flow).
- intros f B;unfold early_call in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+ left;apply andb_true_iff in Core;exact(proj1 Core).
+ right;left;unfold create_rd in Rd;rewrite !orb_true_iff in Rd.
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+ apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B [W|W] Here x p ls rt v z Visit (I0 & Rx) Enter Body Good;[|discriminate W].
assert(Ex:f=strlit "extend_memory").
{ unfold early_call in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R];[|now apply bool_decide_spec in R].
unfold create_rd in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W. }
subst f.
destruct(reached_cut_call account_mark _ _ _ _ _ _ _ _ (reached_root (creation_prefix false) h) Visit Here)as(local & Reach & Call).
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Reach Call)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(record_trans s x z rec Rx);exact(record_extend start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

- intros q Sp Off;congruence.
Qed.

Lemma account_message (start h x:S) ev rec site args:
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn_op_create)h ->
mapped h ->state_frame h=state_frame s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->reached(creation_prefix false)h site x ->calls_here site(strlit "get_account")args ->
gas_cell x ev 112=gas_cell s ev 112.
Proof.
intros Cs R M E B A Buf Ga Fr Gap Stack Init Seed At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(binding_spine_path account_mark account_clear account_closed _ (proj1 account_shape) h x site(proj1 M)At Site)as Path.
destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & Same).
pose proof(early_joint start h t None ev rec Cs R M E Run Logic.I B A Buf Ga Fr Gap Stack Init Seed)as((((_ & _ & _ & Slot) & _) & _) & _).
unfold gas_cell;rewrite <-(f_equal fst Same:memory t=memory x);exact Slot.
Qed.
End Loss.
End Qz23dd.

Module Qz23de.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2380 Qz21e0 Qz2381 Qz2386 Qz2276 Qz21e3 Qz2275 Qz2349 Qz21dc Qz233d Qz2340 Qz2272 Qz226a Qz1f5d Qzd77 Qz1cbe Qzd Qzb Qz157f Qz45e Qz96 Qz136 Qz24e Qzd9f Qz490 Qz26 Qz1eda Qzd6c Qz11a8 Qz1c07 Qzf57 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz1e2 Qzaf Qz9b.
Import Qz12c.
Import Qz23bb Qz233f Qz1cc6.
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


Theorem create_account_site input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->target_location s ev msg bs ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz1d0.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec a z /\record_words x z rec /\gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(create_argument h x ev bs site args p ls rt Mh (proj1(proj1(proj1 Cell))) At Here Enter _ _).
2:{ unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(located_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))). }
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
End Loss.
End Qz23de.

Module Qz23df.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz2331 Qz2387 Qz21e3 Qz2275 Qz2349 Qz233e Qz2390 Qz21dc Qz226c Qz2388 Qz2270 Qz233d Qz234a Qz21e1 Qz225a Qz225b Qz226a Qz21e2 Qz1f5d Qzd77 Qz1cbe Qz12c Qzd Qz157f Qzfa6 Qzfa2 Qz13e3 Qz45e Qz136 Qz2da Qz24e Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz487 Qz1f40 Qzf33 Qzf57 Qz1e Qze13 Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qzf85 Qz1e2 Qz2090 Qzaf Qzb4.
Import Qz489 Qz96 Qz483.
Import Qz233f Qz1cc6.
Import Qz23dd Qz23de Qz2391 Qz1ccb Qz1cc7.
Import Qz1c07 Qz362 Qz21e0.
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


Theorem creation_prefix_joint input ctxt s0 k sys lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->
reached main sys(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz237a.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->target_location s ev msg bs ->creation_buffers s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->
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
destruct(create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb watch
D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).
exact(conj Lz W).
Qed.
End Loss.
End Qz23df.

Module Qz23e0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2393 Qz2399 Qz2398 Qz23df Qz233f Qz2392 Qz21e3 Qz2275 Qz21dc Qz233d Qz225a Qz226a Qz1f5d Qzd77 Qzd Qz257 Qz45f Qz13e3 Qz45e Qz200 Qz136 Qzfc5 Qz26 Qzd6c Qz1caf Qz428 Qz487 Qzf57 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qza0 Qz1e3 Qz45d Qzf Qz15 Qzaf.
Import Qz1c07 Qz362 Qz21e0.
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


Theorem creation_prefix_closed input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz237a.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->target_location s ev msg bs ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(creation_prefix_joint s bs pl rows n bo arr tx log buf address msg fence first lo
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
End Qz23e0.

Module Qz23e1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz2330 Qz1a70 Qz1f6b Qz2328 Qz23a2 Qz23b3 Qzf1f Qz12c Qz1b20 Qz36a Qz3c6 Qz13b8 Qz769 Qz122e.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



(* Retain the original packet witnesses while moving the cut to a
   later point of generic_create. No condition on the new target. *)
Section Push.
Context (bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition saves_on_push (x:S):Prop:=
forall t child next,current_chain t child next ((ev,rec)::tail) ->
upper_switch x t ev rec ->preserves_reservations x t bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell t msg i=gas_cell x msg i) ->
holds(suspended_output ev next)(memory t) ->saved_callers bs tx msg fence first t.

Lemma saves_prefix (s x:S):
saves_on_push s ->upper_switch s x ev rec ->
preserves_reservations s x bs tx msg fence first ->
(forall i,List.In i [32;152;160] ->gas_cell x msg i=gas_cell s msg i) ->
saves_on_push x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct (upper_trans s x t ev rec Up Up')
(preserve_reservations_trans s x t _ _ _ _ _ Pres Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) Out).
Qed.

Lemma saves_start s root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->child_message_links s ev msg ->full_packet s ev rec ->
reserved_log s bs tx msg fence first ev ->
launcher_state bs tx msg fence first s ->saves_on_push s.
Proof.
intros C N Full Links Packet Log (Loc & _ & Saved & _) t child next Ct Up Pres Msg Out.
pose proof Up as(Hi & Keep & _ & Slots).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(switch_saved s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(switch_log s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold child_message_links,load_table in Links |- *;unfold gas_cell in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans (Slots 112 ltac:(cbn;tauto)) Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold gas_cell;rewrite Hi by lia;exact Field.
Qed.
End Push.
End Qz23e1.

Module Qz23e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz23b7 Qz21db Qz2330 Qz20d3 Qz20d2 Qz23a3 Qz23c2 Qz207e Qz23d5 Qz23c0 Qz21e3 Qz2275 Qz2349 Qz23c1 Qz21dc Qz23bf Qz2263 Qz23b2 Qz1f5d Qz21c9 Qz23b3 Qz1f5e Qz1f71 Qzd77 Qz1cbe Qz12c Qzd Qz13e3 Qz45e Qz200 Qz206 Qz136 Qz36a Qz24e Qzd9f Qz490 Qz26 Qz1bc3 Qzd6c Qz1ae7 Qz487 Qzf57 Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qza01 Qz1a0 Qz118b Qzaf.
Import Qz1197 Qz23d2 Qz23dc Qz23d6 Qz23cc BBCopy Qz1d1 Qzfc5.
Import Qz233d Qz23e0 Qz233f Qz2331 Qz21e0 Qz1c07 Qz362 Qzb4.
Import Qz96 Qz23ba Qz1a70.
Import Qz23e1 Qz23a2.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition prepared_creation (s h pre:S) second:Prop:=
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\
executing_stack_state s ev rec /\executing_stack_state pre ev rec /\
gas_cell pre ev 112=gas_cell s ev 112 /\preserves_regions s pre bs tx msg fence first /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
launcher_state bs tx msg fence first pre /\
(Qz21db.current_key h pre ev bs /\indexed_transfer_tables pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\log_between pre ev rec /\
(exists tail root stack,current_chain pre ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
(exists hp,heap_ptr_at pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\paid_tables bs pl rows n bo arr tx log buf msg fence first pre /\
upper_switch s pre ev rec /\
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) /\
saves_on_push bs tx msg fence first ev rec tail s)) /\
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre /\
(forall prior,evaluate(Qz237a.creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) /\
(forall post,paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->gas_cell post ev i=gas_cell pre ev i) ->
launcher_state bs tx msg fence first post) /\
(forall post z,paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->gas_cell post ev i=gas_cell pre ev i) ->
executing_stack_state z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory post q) ->
switch_heap post z bs tx msg fence first ->
launcher_state bs tx msg fence first z) /\
(forall t,switch_evidence pre t bs tx msg fence first ->launcher_state bs tx msg fence first t).

Definition creation_setup (s:S):Prop:=
forall d second h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
state_frame h=state_frame s ->evaluate(creation_prefix second,h)=(r,pre) ->
launch_flow r ->
prepared_creation s h pre second.

Lemma reached_creation_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->launcher_state bs tx msg fence first (dec_clock x) ->
log_ready x bs tx msg fence first ->
creation_setup (dec_clock x).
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
Qzf57.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder (proj1(proj2 Old))):
paid_tables bs pl rows n bo arr tx log buf msg fence first (dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->copy_clear ev rec' watch ->
handler_outside ev rec' watch ->cellP (dec_clock x) ev rec' watch(memory (dec_clock x) watch) ->
paid_context (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
Qz233d.record_words (dec_clock x) pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(creation_prefix_closed (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell) Cls Hand Cell LayoutTick Init Seed Target). }
destruct(creation_site (dec_clock x) ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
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
- refine(launcher_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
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
exact(located_current_key (dec_clock x) h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High)). }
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
exact(saves_start bs tx msg fence first ev rec tail (dec_clock x) root stack
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev)) Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(creation_prefix_closed (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h prior true second None ev rec kb (ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I
Before After Buf Arena Fr Gap (proj1 Xs) Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post (((Reg & St & _ & Field) & (_ & ap & bp & Link) & (_ & _ & PostMarks) & MsgPost & HighPost) & _) RecPost Fields.
refine(launcher_local (dec_clock x) post ev rec tail root stack bs tx msg fence first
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
refine(launcher_local (dec_clock x) z ev rec tail root stack bs tx msg fence first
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
exact(setup_switch (dec_clock x) pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev))
(proj1 Stack) Up Pres Handles Old).
Qed.
End Setup.
End Qz23e2.

Module Qz23e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21e0 Qz21e1 Qz2259 Qz225f Qz2e3 Qz1cbe Qzdaa Qzd Qzb Qz200 Qz24e Qz490 Qz1cc4 Qz1cc0 Qz1cc3 Qz1cc1 Qz1d1 Qz1e Qzfa Qzeb Qz1d0 Qza0 Qza1 Qz1930 Qzf Qz6f Qz1c54.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition funds_path (f:decl 64) (h t:S) r (ev:word 64) (Fail:S->Prop):Prop:=
exists target pre u last,
prefix_target funds_mark [] (function_body f)=Some target /\
evaluate(before_mark funds_mark(function_body f),h)=(None,pre) /\
memory_globals pre=memory_globals u /\
caller_path funds_mark target u(function_body f)h /\ reached(function_body f)h target u /\evaluate(target,u)=(r,last) /\
state_frame t=state_frame last /\ (Fail pre \/ ~rejection_tail pre t ev).

Lemma funds_run (h t:S) f r ev (Fail:S->Prop):
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
(exists v,r=Some(panSem.Return v)) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
evaluate(function_body f,h)=(r,t) ->
(forall pre,rejection_tail pre t ev ->Fail pre) ->
(exists exn,evaluate(before_mark funds_mark(function_body f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/
funds_path f h t r ev Fail.
Proof.
intros Kind Shape Run Lost.
assert(C:exists target,prefix_target funds_mark [] (function_body f)=Some target).
{ destruct Kind as[->| ->];[exists call_target;exact(proj1 call_cut)|exists cc_target;exact(proj1 cc_cut)]. }
destruct C as(target & Cut).
enough((exists exn,evaluate(before_mark funds_mark(function_body f),h)=(Some(Exception(strlit "EvmErr")exn),t)) \/
exists u last,caller_path funds_mark target u(function_body f)h /\reached(function_body f)h target u /\evaluate(target,u)=(r,last))as[(ex & Early)|(u & last & Path & Site & Bind)].
- left;exists ex;exact(conj Early(Lost t(rejection_tail_same t ev))).
- right;destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
exists target,pre,u,last;refine(conj Cut(conj Exec(conj Data(conj Path(conj Site(conj Bind(conj Exit _))))))).
destruct(classic(rejection_tail pre t ev));[left;now apply Lost|now right].
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.

Lemma funds_dispatch (s u y:S) op j ev (Fail:S->Prop):
(op=241 \/op=242) ->mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
source_work statement_steps frame_dispatch_call s=Some j ->state_frame y=state_frame u ->
(forall pre,rejection_tail pre y ev ->Fail pre) ->
(forall pre t z v exn,rejection_tail pre t ev ->mapped t ->state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,v) ->state_frame y=state_frame v ->Fail pre) ->
let f:=opcode_decl op in
exists h t r,reached frame_dispatch_call s(function_body f)h /\state_frame h=state_frame s /\
evaluate(function_body f,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u))) /\
((exists exn,evaluate(before_mark funds_mark(function_body f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/
funds_path f h t r ev Fail).
Proof.
intros Op M Fetch Call W End Loss Caught f.
assert(Kind:f=guestFn_op_call \/f=guestFn_op_callcode)by(unfold f;destruct Op as[->| ->];[now left|now right]).
assert(Four:op=241 \/op=242 \/op=244 \/op=250)by tauto.
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(call_handler_return4 _ s _ z op rv Four Cen Hop DL Run)as(h & t & value & AtH & En & HRun & HEnd).
assert(F:state_frame y=state_frame t)by(rewrite End;exact HEnd).
exists h,t,(Some(panSem.Return value));refine(conj AtH(conj En(conj HRun(conj (or_introl(ex_intro _ value(conj eq_refl F))) _)))).
refine(funds_run h t f _ ev Fail Kind (or_introl(ex_intro _ value eq_refl)) HRun _).
intros pre Tail;apply Loss;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as(C & Path).
exact(conj(watch_frame o t y _ _ _ _ _ _ _ _ F C)(refund_trans _ _ _ Path(refund_same _ _ F))).
- destruct(call_handler_exception4 _ s _ z op exn Four Cen Hop DL Run)as(h & t & AtH & En & HRun & HEnd).
exists h,t,(Some(Exception(strlit "EvmErr")exn));refine(conj AtH(conj En(conj HRun(conj _ _)))).
+ right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z));exact(conj eq_refl(conj HEnd(conj eq_refl Handler))).
+ refine(funds_run h t f _ ev Fail Kind (or_intror(ex_intro _ exn eq_refl)) HRun _).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
intros pre Rt;exact(Caught pre t (set_var(strlit "err")exn(set_locals(locals s)z)) u exn Rt
(mapped_preserved _ _ _ _ HRun Mh) HEnd eq_refl Handler End).
Qed.
End Qz23e3.

Module Qz23e4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz21df Qz21e0 Qz1d8a Qz21e1 Qz2259 Qze14 Qzd Qz972 Qzb Qz136 Qze0d Qz1c53 Qz1c4c Qz1c07 Qz1c2d Qz1cc4 Qz1cc0 Qz487 Qz1f42 Qz1e Qzeeb Qz49c Qz2ef Qz8a Qz22 Qz1d0 Qza0 Qza1 Qz4a1 Qzf Qzc7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Definition reject_body (p:prog 64):=Seq cr_push(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq clear_empty p)).
Example funds_reject_shape:
cc_reject=reject_body(Seq cr_s1 cr_s2) /\call_reject=reject_body(Seq cr_s1(Seq cr_s2 cr_if)).
Proof. split;reflexivity. Qed.


Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>copy_watch h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Away:forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w).


Lemma clear_empty_watch (x z:state 64 F):
mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(proj1(proj2(proj1 Q)))as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qzc7.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(ordinary_call_exit _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
refine(watch_refund h initial bs tx msg fence first ev rec a Fr Gap Away x (set_locals(locals x)u) G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
Qed.

Lemma funds_stack_watch p (s t:state 64 F) r:
checked_effects(effect_function stack_effect 1)p=true ->
mapped s ->W s ->evaluate(p,s)=(r,t) ->launch_flow r ->W t.
Proof.
intros C M (Q & Path) Run Flow.
split;[exact(watch_stack p h s t ev rec 1 r bs tx msg fence first a C M Fr Gap Clear Run Flow Q)|].
exact(refund_trans initial s t Path(refund_stack p s t ev rec 1 r C M Fr (proj1(proj1(proj2 Q)))Run Flow)).
Qed.

Lemma funds_reject_done (s t:state 64 F) p:
(p=cc_reject \/p=call_reject) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=reject_body(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold reject_body in Run.
destruct(seq_done _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(funds_stack_watch cr_push s m1 None Ck M Q Push Logic.I)as Q1.
pose proof(mapped_preserved _ _ _ _ Push M)as M1.
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(seq_done _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(clear_empty_watch d m2 M1(watch_move h initial bs tx msg fence first ev rec a m1 d eq_refl Q1)Rc)as Q2.
pose proof(mapped_preserved _ _ _ _ Rc M1)as M2.
destruct(seq_done _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(watch_store h initial bs tx msg fence first ev rec a Fr Gap Away m2 m3 _ _ W1 Q2 St1)as Q3.
refine(watch_move h initial bs tx msg fence first ev rec a u (leave_local m1 u(strlit "empty")) eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(watch_store h initial bs tx msg fence first ev rec a Fr Gap Away m3 u _ _ W2 Q3 Rest2).
- destruct(seq_done _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S2 in St2.
pose proof(watch_store h initial bs tx msg fence first ev rec a Fr Gap Away m3 m4 _ _ W2 Q3 St2)as Q4.
exact(watch_optional h initial bs tx msg fence first ev rec a Fr Gap Away m4 u
(mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1 M2))Q4 IfR).
Qed.

Lemma funds_reject_throw (s t:state 64 F) p ex:
(p=cc_reject \/p=call_reject) ->mapped s ->W s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq cr_push q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold reject_body;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Safe m t ex(proj1(mapped_preserved _ _ _ _ Push M))Rest).
- exact(funds_stack_watch cr_push s t _ (proj1 cr_checks) M Q Push eq_refl).
Qed.
End Rejection.

Lemma funds_entry {F} p q target (h pre u:state 64 F) ev:
mapped h ->evaluate(p,h)=(None,pre) ->memory_globals pre=memory_globals u ->
reached q h target u ->rejection_tail pre u ev.
Proof.
intros M Run Eq R o bs tx msg fence first rec a Fr Gap Cls Away (Regions & Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Heap:operand_heap pre u).
2:{ exact(conj(conj(regions_operand o pre u _ _ _ _ _ Heap Regions)
(cellP_data pre u ev rec a _ (eq_sym Eq) Cell))(refund_memory pre u Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory u);reflexivity.
Qed.

Lemma funds_end {F} (pre m last t:state 64 F) ev r:
mapped m ->rejection_tail pre m ev ->state_frame t=state_frame last ->
(last=m \/evaluate(Qz1c53.after_started,m)=(r,last)) ->launch_flow r ->
rejection_tail pre t ev.
Proof.
intros M Tail Exit End Fl o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
apply(watch_move o pre bs tx msg fence first ev rec a last t Exit).
destruct End as[->|Run];[exact W|].
exact(funds_stack_watch o pre bs tx msg fence first ev rec a Fr Gap Cls _ m last r started_tail_checked M W Run Fl).
Qed.

Lemma insufficient_tail {F} (pre u m:state 64 F) ev p r:
mapped u ->rejection_tail pre u ev ->(p=cc_reject \/p=call_reject) ->
evaluate(p,u)=(r,m) ->(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
rejection_tail pre m ev.
Proof.
intros M Tail Kind Run Exit o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
destruct Exit as[->|(ex & ->)].
- exact(funds_reject_done o pre bs tx msg fence first ev rec a Fr Gap Cls Away u m p Kind M W Run).
- exact(funds_reject_throw o pre bs tx msg fence first ev rec a Fr Gap Cls u m p ex Kind M W Run).
Qed.
End Qz23e4.

Module Qz23e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1 Qz1f60 Qz23e3 Qz23e4 Qz2259 Qz2258 Qz225f Qz1cbe Qzd Qz2ce Qzb Qz2d0 Qz136 Qz24e Qzd9f Qz1c53 Qz1c2d Qz1cc4 Qz1cc0 Qz1cc1 Qz487 Qz1e Qzfa Qz2ef Qz1d0 Qza0 Qza1 Qzf Qz982 Qzaf Qz171.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.
Section Funds.
Context (f:decl 64) (h pre u last t:S) (ev:word 64).
Local Abbreviation body:=(function_body f).
Hypotheses (M:mapped h) (Prefix:evaluate(before_mark funds_mark body,h)=(None,pre))
(Data:memory_globals pre=memory_globals u) (Exit:state_frame t=state_frame last)
(Bad:~rejection_tail pre t ev).

Lemma funds_active en:
reached body h begin_generic en ->memory_globals en=memory_globals u ->
active_child en ev /\empty_word en.
Proof.
intros R En;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Prefix (eq_trans Data(eq_sym En)) R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg & Sx & _) & _).
exfalso;apply N;pose proof(proj1 Sx)as(Ev & _ & Empty & _);exact(conj Ev Empty).
Qed.

Definition funds_launch (r:option(result 64)):Prop:=
exists en mid value,r=Some(panSem.Return value) /\reached body h begin_generic en /\
active_child en ev /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\state_frame t=state_frame mid /\paid_addresses u en.

Lemma funds_paid m r pay:
(pay=cc_pay \/pay=call_pay) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(Qz1c53.after_started,m)=(r,last) ->
launch_flow r ->funds_launch r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h begin_generic en /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en).
{ exact(paid_run _ _ _ _ _ Pay (proj1 Mu)Site Run). }
destruct C as(en & flag & mid & Reach & En & Gen & Frame & Started & Addresses).
destruct(funds_active en Reach En)as(A & empty & Empty).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:has_word m(strlit "started")(n2w 1))by exact Started.
destruct(started_tail_return _ _ _ Key Tail)as(value & ->).
pose proof(Qz1c53.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj (eq_trans Exit Frame) Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(reject_depth en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
refine(funds_end pre m last t ev r (mapped_preserved _ _ _ _ Run Mu) _ Exit (or_intror Tail) Flow).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a mid m Frame
(reject_watch o pre bs tx msg fence first ev rec a Fr Gap Cls Away en mid flag Me
(funds_entry _ _ _ h pre en ev M Prefix (eq_trans Data(eq_sym En)) Reach o bs tx msg fence first rec a Fr Gap Cls Away Q)Depth)).
Qed.

Lemma funds_paid_throw pay ex:
(pay=cc_pay \/pay=call_pay) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h begin_generic en ->guest_arenas en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h begin_generic en /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\state_frame last=state_frame mid).
{ destruct Pay as[->| ->];[exact(cc_pay_throw _ _ _ _ ex(proj1 Mu)Site Run)|exact(call_pay_throw _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en & mid & R & En & Gen & Frame).
destruct(funds_active en R En)as(A & Empty).
apply Bad;exact(throw_generic_tail_prefix h pre en mid t f _ ev ex M Prefix (eq_trans Data(eq_sym En)) R A Empty (Arena en R) Gen (eq_trans Exit Frame)).
Qed.

Lemma funds_suffix reject pay r:
(reject=cc_reject \/reject=call_reject) ->(pay=cc_pay \/pay=call_pay) ->
let test:=If check_funds reject pay in
falls_through test=true ->reached body h (Seq test Qz1c53.after_started)u ->
evaluate(Seq test Qz1c53.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h begin_generic en ->guest_arenas en) ->funds_launch r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(funds_entry _ _ _ h pre u ev M Prefix Data Site)as Head.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m & Test & Tail)|(_ & Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(funds_end pre m last t ev r (mapped_preserved _ _ _ _ Test Mu)
(insufficient_tail pre u m ev reject None Mu Head Reject Test (or_introl eq_refl))Exit(or_intror Tail)Fl).
+ exact(funds_paid m r pay Pay Mu Reach Test Tail Fl).
- pose proof(falls_through_sound test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(funds_end pre last last t ev _ (mapped_preserved _ _ _ _ Test Mu)
(insufficient_tail pre u last ev reject _ Mu Head Reject Test (or_intror(ex_intro _ ex eq_refl)))Exit(or_introl eq_refl)Fl).
+ exfalso;exact(funds_paid_throw pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.


Lemma funds_geometry f (h pre u last t en:S) ev:
mapped h ->evaluate(before_mark funds_mark(function_body f),h)=(None,pre) ->
memory_globals pre=memory_globals u ->memory_globals en=memory_globals u ->
reached(function_body f)h begin_generic en ->
state_frame t=state_frame last ->~rejection_tail pre t ev ->
exists rec,frame_record ev /\w2n rec+104<=w2n ev /\child_arena en rec.
Proof.
intros M Run Data En R _ Bad;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Run (eq_trans Data(eq_sym En)) R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg & Sx & _) & _).
exfalso;apply N;exists rec;split;[exact Fr|split;[exact Gap|]].
destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto.
Qed.

Theorem funds_success (f:decl 64) (h t:S) r ev:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached(function_body f)h begin_generic en ->guest_arenas en) ->
funds_path f h t r ev (fun _=>False) ->
exists pre u,evaluate(before_mark funds_mark(function_body f),h)=(None,pre) /\
(exists target,caller_path funds_mark target u(function_body f)h) /\
memory_globals pre=memory_globals u /\funds_launch f h u t ev r /\
(forall en,reached(function_body f)h begin_generic en ->memory_globals en=memory_globals u ->
exists rec,frame_record ev /\w2n rec+104<=w2n ev /\child_arena en rec).
Proof.
intros Kind M Flow Ga (target & pre & u & last & Cut & Prefix & Data & Path & At & Run & Exit & [Bad|Bad]);[contradiction|].
exists pre,u;refine(conj Prefix(conj (ex_intro _ target Path)(conj Data(conj _ _)))).
2:{ intros en R E;exact(funds_geometry f h pre u last t en ev M Prefix Data E R Exit Bad). }
destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Run.
exact(funds_suffix _ h pre u last t ev M Prefix Data Exit Bad call_reject call_pay r
(or_intror eq_refl)(or_intror eq_refl)Ft At Run Flow Ga).
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Run.
exact(funds_suffix _ h pre u last t ev M Prefix Data Exit Bad cc_reject cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Run Flow Ga).
Qed.
End Qz23e5.

Module Qz23e6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23e4 Qz2333 Qzd Qz972 Qzb Qz13e3 Qz136 Qz1c4c Qz1c2d Qz1cc4 Qz1cc0 Qz1f42 Qz1e Qz8a Qz22 Qz4a1 Qzf Qzc7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context (ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma clear_empty_local (x z:S):
mapped x ->executing_stack_state x ev rec ->evaluate(clear_empty,x)=(None,z) ->local_refund ev rec x z.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qzc7.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(ordinary_call_exit _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
refine(refund_fields_step ev rec Fr Gap x (set_locals(locals x)u) G D B _ Sx).
intros addr Free;apply Keep;intros i In;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
Qed.

Lemma paid_reject_return (s t:S) p:
(p=cc_reject \/p=call_reject) ->mapped s ->executing_stack_state s ev rec ->
evaluate(p,s)=(None,t) ->local_refund ev rec s t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=reject_body(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold reject_body in Run.
destruct(seq_done _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(refund_phrase_step ev rec Fr Gap cr_push s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(mapped_preserved _ _ _ _ Push M)as M1.
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(seq_done _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(clear_empty_local d m2 M1 (proj1(proj1 Q1)) Rc)as Q2.
pose proof(mapped_preserved _ _ _ _ Rc M1)as M2.
destruct(seq_done _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(refund_store_step ev rec Fr Gap m2 m3 _ _ W1 (proj1(proj1 Q2)) St1)as Q3.
assert(Final:local_refund ev rec m3 u).
{ destruct End as[->| ->].
- exact(refund_store_step ev rec Fr Gap m3 u _ _ W2 (proj1(proj1 Q3)) Rest2).
- destruct(seq_done _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S2 in St2.
pose proof(refund_store_step ev rec Fr Gap m3 m4 _ _ W2 (proj1(proj1 Q3)) St2)as Q4.
exact(refund_join ev rec m3 m4 u Q4 (refund_optional_step ev rec Fr Gap m4 u
(mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1 M2))(proj1(proj1 Q4)) IfR)). }
exact(refund_join ev rec s m1 (leave_local m1 u(strlit "empty")) Q1 (refund_join ev rec m1 m2 u Q2 (refund_join ev rec m2 m3 u Q3 Final))).
Qed.

Lemma paid_reject_throw (s t:S) p ex:
(p=cc_reject \/p=call_reject) ->mapped s ->executing_stack_state s ev rec ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->local_refund ev rec s t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq cr_push q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold reject_body;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Safe m t ex(proj1(mapped_preserved _ _ _ _ Push M))Rest).
- exact(refund_phrase_step ev rec Fr Gap cr_push s t 1 _ (proj1 cr_checks) M Q Push eq_refl).
Qed.
End PaidReject.
End Qz23e6.

Module Qz23e7.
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

Import Qz2334 Qz2330 Qz2333 Qz207e Qz23e6 Qz13e3 Qz200 Qz136 Qzd9f Qz1c53 Qz1cc4 Qz1cc0 Qz1e Qza0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PaidExit.
Context (start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(launcher_state bs tx msg fence first).




Lemma paid_refund_caught (u last z v:S) ev rec ex:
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
exact(refund_launcher start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post (proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (refund_join ev rec u last y A B)).
Qed.



End PaidExit.
End Qz23e7.

Module Qz23e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd9f Qz23d6 Qz23b4 Qz2333 Qz2338 Qz1f60 Qz23e6 Qz2258 Qz1cbe Qzd Qzb Qz13e3 Qz136 Qze0d Qz1c53 Qz1c2d Qz1cc4 Qz1cc0 Qz1cc1 Qz487 Qz1e Qzfa Qz2ef Qz1d0 Qza0 Qza1 Qzf Qz982 Qzaf Qz171.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.

Definition paid_entry (f:decl 64) (h u t:S) ev (r:option(result 64)):Prop:=
exists en mid value,r=Some(panSem.Return value) /\reached (function_body f) h begin_generic en /\
active_child en ev /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\state_frame t=state_frame mid /\
paid_addresses u en /\(paid_output_ready u ev ->output_fits_call en ev).

Section Paid.
Context (f:decl 64) (h u last:S) (ev rec:word 64).
Local Abbreviation body:=(function_body f).
Hypotheses (M:mapped h) (Fr:frame_record ev) (Gap:w2n rec+104<=w2n ev)
(Live:executing_stack_state u ev rec) (Bad:~local_refund ev rec u last).

Lemma paid_seed en:
reached body h begin_generic en ->memory_globals en=memory_globals u ->
be en=be u ->memaddrs en=memaddrs u ->local_refund ev rec u en.
Proof.
intros R E B D.
refine(refund_fields_step ev rec Fr Gap u en (f_equal snd E) D B _ Live).
intros a _;now rewrite(f_equal fst E:memory en=memory u).
Qed.

Lemma paid_local m r pay:
(pay=cc_pay \/pay=call_pay) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(Qz1c53.after_started,m)=(r,last) ->
launch_flow r ->paid_entry f h u last ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h begin_generic en /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en /\(paid_output_ready u ev ->output_fits_call en ev)).
{ exact(paid_run_with_output _ _ _ _ _ ev Pay (proj1 Mu)Site Run). }
destruct C as(en & flag & mid & Reach & En & Gen & Frame & Started & Addresses).
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(paid_seed en Reach En
(eq_trans(reached_byte_order _ _ _ _ Reach)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(proj1(proj1 Base))as Stack.
pose proof(proj1 Stack)as(A & _ & (empty & Empty) & _).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:has_word m(strlit "started")(n2w 1))by exact Started.
destruct(started_tail_return _ _ _ Key Tail)as(value & ->).
pose proof(Qz1c53.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj Frame Addresses)))))).
- exfalso;apply Bad.
pose proof(reject_depth en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
pose proof(refund_depth ev rec Fr Gap en mid flag Me Stack Depth)as W.
pose proof(refund_equal ev rec mid m Frame(proj1(proj1 W)))as Fm.
pose proof(refund_phrase_step ev rec Fr Gap _ m last 1 _ started_tail_checked
(mapped_preserved _ _ _ _ Run Mu)(proj1(proj1 Fm)) Tail Flow)as Ft.
exact(refund_join ev rec u en last Base(refund_join ev rec en mid last W(refund_join ev rec mid m last Fm Ft))).
Qed.

Lemma paid_local_throw pay ex:
(pay=cc_pay \/pay=call_pay) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h begin_generic en ->guest_arenas en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h begin_generic en /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\state_frame last=state_frame mid).
{ destruct Pay as[->| ->];[exact(cc_pay_throw _ _ _ _ ex(proj1 Mu)Site Run)|exact(call_pay_throw _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en & mid & R & En & Gen & Frame).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(paid_seed en R En
(eq_trans(reached_byte_order _ _ _ _ R)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(refund_throw ev rec Fr Gap en mid ex Me (Arena en R)(proj1(proj1 Base)) Gen)as W.
apply Bad;exact(refund_join ev rec u en last Base(refund_join ev rec en mid last W
(refund_equal ev rec mid last Frame(proj1(proj1 W))))).
Qed.

Lemma paid_suffix reject pay r:
(reject=cc_reject \/reject=call_reject) ->(pay=cc_pay \/pay=call_pay) ->
let test:=If check_funds reject pay in
falls_through test=true ->reached body h (Seq test Qz1c53.after_started)u ->
evaluate(Seq test Qz1c53.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h begin_generic en ->guest_arenas en) ->paid_entry f h u last ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m & Test & Tail)|(_ & Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad.
pose proof(paid_reject_return ev rec Fr Gap u m reject Reject Mu Live Test)as W.
exact(refund_join ev rec u m last W(refund_phrase_step ev rec Fr Gap _ m last 1 _ started_tail_checked
(mapped_preserved _ _ _ _ Test Mu)(proj1(proj1 W)) Tail Fl)).
+ exact(paid_local m r pay Pay Mu Reach Test Tail Fl).
- pose proof(falls_through_sound test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(paid_reject_throw ev rec Fr Gap u last reject ex Reject Mu Live Test).
+ exfalso;exact(paid_local_throw pay ex Pay Mu Reach Test Arena).
Qed.
End Paid.
End Qz23e8.

Module Qz23e9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz23ce Qz225c Qz2331 Qz21e3 Qz2275 Qz2349 Qz21dc Qz226c Qz2388 Qz2270 Qz23a8 Qz21e1 Qz225a Qz226a Qz21e2 Qz1f5d Qz2269 Qzd77 Qz12c Qzd Qz157f Qzfa6 Qzfa2 Qz13eb Qz13e3 Qz45e Qz96 Qz136 Qz2da Qzfc5 Qz26 Qzd6c Qz487 Qz1f40 Qzf33 Qzf57 Qz11f0 Qz1e Qze13 Qz959 Qz11e9 Qz2ef Qz23cc Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz279 Qz1e3 Qzf Qz1d49 Qz15 Qzf85 Qz1e2 Qz2092 Qz2090 Qzaf Qzb4.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Lemma length_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz15.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz1d0.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->gas_cell z ev 32=gas_cell x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run (target & Addr & Mode).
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
unfold gas_cell;destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(reached_initialized_ext_high_cell input ctxt s0 k sys sys en z target v (ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_root _ _) Path U P Time Sponge Idx Order Addr Mode Sp (N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound) Run).
Qed.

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

Lemma length_tables start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz15.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(before_expansion(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz1d0.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->gas_cell z ev 32=gas_cell x ev 32) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\gas_cell pre ev 32=gas_cell s ev 32.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive) Init Safe Price Lookup Seed.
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

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
refine(length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\target_cells s x ev msg) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (I0 & Rx) Enter Body Good.
destruct(reached_cut_call paid_expand_mark _ _ _ _ _ _ _ _ (reached_root _ _) Visit Here)as(site0 & Site0 & Here0).
clear Visit Here site;rename site0 into site,Site0 into Visit,Here0 into Here.
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz1d0.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\gas_cell z' ev 32=gas_cell y ev 32).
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
split;[|rewrite <-Rx;unfold gas_cell;apply High;destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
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
refine(price_suffix en z val (fun y=>Live ev rec a y /\gas_cell y ev 32=gas_cell s ev 32) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact Ru.
* intros u y Fresh (Lu & Ru);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
rewrite <-Ru;unfold gas_cell;apply Hi;destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp).
exact(conj Ly(eq_trans Kp Rx)).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz(eq_trans Kp Rx)).
- split.
2:{ unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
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
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz23e9.

Module Qz23ea.
Import Qza0.
Import Qzdaa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Import Qz23c4 Qz23c6 Qz251 Qz160 Qz11db Qz985 Qze97 Qz490 Qzf85 Qz1d1 Qzfa Qz27c.
Import Qz23c9 Qz1adf Qz2e3 Qz24e Qz1d0 Qz4a6 Qz258 Qz2da Qz256 ProtectedGlobal Qz795 Qz79b Qz1e3 Qz2ef Qz37d Qz257 Qzda6 Qzb4.
Import Qz23ca Qz963 Qz986.
Import Qz23d9 Qz23cb Qzfb3 Qz2d4 Qzf72 Qzfaa Qzd9 Qzef5 Qz1db.
Import Qz23cc Qzf7c Qzf6b Qz279.
Definition output_keys:=[strlit "out_start";strlit "out_size"].
Definition output_sat key name tail:prog 64:=DecCall(strlit key)One(strlit "sat_word")[Var Local(strlit name)]tail.
Definition output_site op:=output_sat "os" "out_start"(output_sat "osz" "out_size"(started_site(operand_suffix op))).
Definition offset_sat_mark(p:prog 64):=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "os")|_=>false end.
Example after_expansion_converts op:op=244 \/op=250 ->
prefix_target offset_sat_mark output_keys(after_paid_expansion op)=Some(output_site op).
Proof. intros[->| ->];reflexivity. Qed.
Import Qz79b Qz163 Qz255 Qz986 Qz248 Qz1dd Qz79c.
Definition output_setup op:=before_mark offset_sat_mark(after_paid_expansion op).

Lemma output_setup_frame {F} op(s t:state 64 F)ev:
(op=244 \/op=250) ->code s=guest_table ->active_child s ev ->evaluate(output_setup op,s)=(None,t) ->
active_child t ev /\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:direct_writer_check(slot_write [72])(fun _ _=>false)setup_reader(output_setup op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:checked_writes(output_setup op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")leaves_active(output_setup op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(run_keeps_key _ _ (proj1 active_writer_table)(output_setup op,s) C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:table_writes_separate(output_setup op)s addr).
{ apply(direct_writer_footprint(slot_write [72])(fun _ _=>false)setup_reader _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(excluded_body any_store setup_reader setup_reads_only u f args b ls rt (path_code _ _ C _ _ At) En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(excluded_reach any_store setup_reader setup_reads_only _ (set_locals ls(dec_clock u)) _ st (path_code _ _ C _ _ At) Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(checked_slot_word _ _ _ _ _ _ _ Ok (eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C G At))Ev) D V)as(i & w & [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(run_memory_cell (output_setup op)s addr C Foot (_,_) (reached_root _ _) Valid _ _ Run).
Qed.

Lemma returned_sat_binding {F} root(start s t:state 64 F)key name tail a b c d rv:
code start=guest_table ->reached root start(output_sat key name tail)s ->
FLOOKUP(locals s)(strlit name)=Some(call_value a b c d) ->
evaluate(output_sat key name tail,s)=(Some(panSem.Return rv),t) ->
exists u last,reached root start tail u /\memory_globals u=memory_globals s /\locals u=locals s |+ (strlit key,ValWord(saturated_operand a b c d)) /\evaluate(tail,u)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last.
Proof.
intros C At V E;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & w & z & last & Args & L & B & Call & K & Rest).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
pose proof L as LocalLook;unfold lookup_code in L;rewrite(reached_code _ _ _ _ At),C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(sat_word_result en z a b c d _ eq_refl Call)as ->;pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad) (function_body guestFn_sat_word) ltac:(vm_compute;reflexivity) en z _ (eq_trans(reached_code _ _ _ _ At)C) Call)as Data end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs' & pc' & ls' & rt' & w' & z' & last' & A' & L' & B' & R' & Back).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs')in A';cbn[extra.OPT_MMAP eval]in A';rewrite V in A';injection A' as <-.
rewrite LocalLook in L';injection L' as <- <- <-;rewrite Call in B';injection B' as <- <-;rewrite Rest in R';injection R' as <-.
eexists;exists last;split;[exact K|split;[exact Data|split;[reflexivity|split;[exact Rest|rewrite Back;reflexivity]]]].
Qed.
Theorem expanded_output_actuals {F} op(s t:state 64 F)a b c d i j k l rv:
(op=244 \/op=250) ->code s=guest_table ->
FLOOKUP(locals s)(strlit "out_start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "out_size")=Some(call_value i j k l) ->
evaluate(after_paid_expansion op,s)=(Some(panSem.Return rv),t) ->
exists site last,reached(after_paid_expansion op)s(started_site(operand_suffix op))site /\
has_word site(strlit "os")(saturated_operand a b c d) /\has_word site(strlit "osz")(saturated_operand i j k l) /\
evaluate(started_site(operand_suffix op),site)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
(forall ev,active_child s ev ->active_child site ev /\forall addr,addr<>(ev+n2w 72)%w ->memory site addr=memory s addr).
Proof.
intros Op C Off Size Run.
destruct(checked_prefix_path _ _ _ _ (after_expansion_converts op Op) _ _ _ _ _ (reached_root _ s) Run)as(u & z & Path & At & Keys & E).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(endc & Outer & Ez);rewrite Run in Outer;injection Outer as <-.
destruct(returned_sat_binding _ _ u z "os" "out_start" _ a b c d rv C At (eq_trans(Keys (strlit "out_start") ltac:(cbn;auto))Off) E)as(v & z' & Av & Dv & Lv & E' & Ez').
assert(V:FLOOKUP(locals v)(strlit "out_size")=Some(call_value i j k l))by(rewrite Lv,FLOOKUP_UPDATE;exact(eq_trans(Keys (strlit "out_size") ltac:(cbn;auto))Size)).
destruct(returned_sat_binding _ _ v z' "osz" "out_size" _ i j k l rv C Av V E')as(site & last & Visit & Ds & Ls & End & Elast).
exists site,last;split;[exact Visit|];split;[unfold has_word;rewrite Ls,FLOOKUP_UPDATE,Lv,FLOOKUP_UPDATE;reflexivity|split;[unfold has_word;rewrite Ls,FLOOKUP_UPDATE;reflexivity|split;[exact End|split;[exact(eq_trans Ez(eq_trans Ez' Elast))|]]]].
intros ev Active;destruct(before_mark_state _ _ _ _ _ Path)as(finish & Prefix & Df).
destruct(output_setup_frame op s finish ev Op C Active Prefix)as(Act & Keep).
pose proof(eq_trans Ds(eq_trans Dv(eq_sym Df)))as Data;split.
- unfold active_child;rewrite(f_equal snd Data:globals site=globals finish);exact Act.
- intros addr H;rewrite(f_equal fst Data:memory site=memory finish);exact(Keep addr H).
Qed.
End Qz23ea.

Module Qz23eb.
Import Qzf7d Qza0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qz23c3 Qzfb2 Qz2c1 Qz9d Qzc4 Qzf0e.
Import Qz23c4 Qz23c6 Qz251 Qz160 Qz11db Qz985 Qze97 Qz490 Qzf85 Qz1d1 Qzfa Qz27c.
Import Qz23c9 Qz1adf Qz2e3 Qz24e Qz1d0 Qz4a6 Qz258 Qz2da Qz256 ProtectedGlobal Qz795 Qz79b Qz1e3 Qz2ef Qz37d Qz257 Qzda6 Qzb4.
Import Qz23ca Qz963 Qz986.
Import Qz23d9 Qz23cb Qzfb3 Qz2d4 Qzf72 Qzfaa Qzd9 Qzef5 Qz1db.
Import Qz23cc Qzf7c Qzf6b Qz279.
Import Qz23ea.
Import Qz769 Qz23da.
Lemma generic_output_formals {F} op(s:state 64 F)vs pc ls rt off size:
(op=244 \/op=250) ->has_word s(strlit "os")off ->has_word s(strlit "osz")size ->
extra.OPT_MMAP(eval s)(fst(started_parts(operand_suffix op)))=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(pc,(ls,rt)) ->
pc=function_body guestFn_generic_call /\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply evaluated_argument_at;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply evaluated_argument_at;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
injection Look as <- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
End Qz23eb.

Module Qz23ec.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd.
Import words.
Import panProps.
Import Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import asm.
Import Qz33f Qz340 Qzc4 Qz1d6 Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz4b5.
Import Qz34e.
Import Qz1e Qzaf Qzed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Import asm.
Import Qz33f Qz340 Qzc4 Qz1d6 Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34e.
Import Qz8e.
Import Qz509 Qz248 Qz4b6 Qz350 Qz351 Qz459.

Import Qz17ec Qz27a Qz982 Qz490.
Definition generic_mark (p:prog 64):bool:=match p with
|Dec k _ (Var Global g) (Seq (panLang.Call _ f _) (Dec m _ _ _)) =>
bool_decide(k=strlit "empty") && bool_decide(g=strlit "evm_empty") && bool_decide(f=strlit "set_retdata") && bool_decide(m=strlit "msg")
|_=>false end.
Definition outside_generic f:=negb(existsb(fun g=>bool_decide(f=g))(sys_bad++map strlit
["generic_create";"op_create";"op_create2";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_create_message";"process_message";"process_message_call";"process_transaction";"run_frames"])).
Fixpoint unique_generic (p:prog 64):bool:=negb(generic_mark p) &&
match p with
|Seq a b=>excludes_site generic_mark outside_generic a &&unique_generic b
|Dec _ _ _ b=>unique_generic b
|DecCall _ _ f _ b=>if bool_decide(f=strlit "generic_call") then excludes_site generic_mark outside_generic b
else outside_generic f && unique_generic b
|_=>false end.
Example generic_checks:
forallb(excluded_entry generic_mark outside_generic)(functions guestAst)=true /\
(match begin_generic with Dec _ _ _ b=>excludes_site generic_mark outside_generic b|_=>false end)=true /\
unique_generic(function_body guestFn_op_staticcall)=true /\
unique_generic(function_body guestFn_op_delegatecall)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guest_table guestAst evaluate.
Lemma generic_excluded {F} p(s t:state 64 F):
code s=guest_table ->excludes_site generic_mark outside_generic p=true ->
reached p s begin_generic t ->False.
Proof.
intros C X R;pose proof(excluded_reach _ _ (proj1 generic_checks) _ _ _ _ C X R)as Bad;discriminate Bad.
Qed.
Lemma no_generic_reentry {F}(s t:state 64 F):code s=guest_table ->reached begin_generic s begin_generic t ->s=t.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & E)|(p & u & Step & More)];[exact E|].
rewrite begin_generic_shape in Step;inversion Step;subst;exfalso.
exact(generic_excluded _ _ _ (child_code _ _ _ _ C Step) (proj1(proj2 generic_checks)) More).
Qed.
Local Opaque begin_generic.
Lemma generic_next {F} p(s t:state 64 F):
generic_mark p=false ->reached p s begin_generic t ->
exists q u,child_run p s q u /\reached q u begin_generic t.
Proof.
assert(M:generic_mark begin_generic=true)by(rewrite begin_generic_shape;reflexivity).
intros B R;destruct(reach_first _ _ _ _ R)as[(-> & _)|E];[congruence|exact E].
Qed.

Lemma generic_binding_entry {F} k sh args b(s t:state 64 F):
code s=guest_table ->excludes_site generic_mark outside_generic b=true ->
reached (DecCall k sh(strlit "generic_call")args b)s begin_generic t ->
exists ls rt,Qz1d0.entry_call s(strlit "generic_call")args begin_generic ls rt /\t=set_locals ls(dec_clock s).
Proof.
intros C X R;destruct(generic_next (DecCall k sh(strlit "generic_call")args b) _ _ eq_refl R)as(q & u & Step & More).
pose proof(child_code _ _ _ _ C Step)as Cu.
inversion Step;subst.
- match goal with E:Qz1d0.entry_call _ _ _ ?body _ _ |- _=>
assert(Eq:body=begin_generic)by(destruct E as(vs & _ & L & _);rewrite C in L;exact(generic_body_lookup _ _ _ _ L));subst body end.
do 2 eexists;split;[eassumption|symmetry;exact(no_generic_reentry _ _ Cu More)].
- exfalso;exact(generic_excluded _ _ _ Cu X More).
Qed.

Lemma generic_binding_tail {F} k sh f args b(s t:state 64 F):
code s=guest_table ->outside_generic f=true ->
reached (DecCall k sh f args b)s begin_generic t ->
exists body ls rt v z,Qz1d0.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
reached b(set_var k v(set_locals(locals s)z)) begin_generic t.
Proof.
intros C Fok R;destruct(generic_next (DecCall k sh f args b) _ _ eq_refl R)as(q & u & Step & More).
pose proof(child_code _ _ _ _ C Step)as Cu.
inversion Step;subst.
- exfalso;eapply generic_excluded;[exact Cu| |exact More].
eapply excluded_body;[exact(proj1 generic_checks)|exact C|eassumption|exact Fok].
- do 5 eexists;split;[eassumption|split;[eassumption|exact More]].
Qed.

Theorem unique_generic_sound {F} p:forall(s a b:state 64 F),code s=guest_table ->unique_generic p=true ->
reached p s begin_generic a ->reached p s begin_generic b ->a=b.
Proof.
induction p;intros s0 x y C Check R S;cbn[unique_generic]in Check;apply andb_true_iff in Check as[Off H];try discriminate H;
apply negb_true_iff in Off.
- destruct(generic_next _ _ _ Off R)as(q & u & Step & More).
destruct(generic_next _ _ _ Off S)as(q' & u' & Step' & More').
pose proof(child_code _ _ _ _ C Step)as Cu.
inversion Step;subst;inversion Step';subst.
eapply IHp;[exact Cu|exact H|exact More|].
match goal with E:eval _ _=Some _,E':eval _ _=Some _ |- _=>rewrite E in E';injection E' as <-;exact More' end.
- apply andb_true_iff in H as[X T].
assert(Next:forall z,reached(Seq p1 p2)s0 begin_generic z ->exists u,evaluate(p1,s0)=(None,u) /\reached p2 u begin_generic z).
{ intros z Z;destruct(generic_next _ _ _ Off Z)as(q & u & Step & More);inversion Step;subst.
- exfalso;exact(generic_excluded _ _ _ C X More).
- eexists;split;[eassumption|exact More]. }
destruct(Next _ R)as(u & E & M);destruct(Next _ S)as(w & E' & M').
rewrite E in E';injection E' as <-;exact(IHp2 u x y (eq_trans(evaluate_code_invariant _ _ _ _ E) C) T M M').
- match type of H with context[bool_decide(?fn=strlit "generic_call")]=>destruct(bool_decide(fn=strlit "generic_call"))eqn:B end.
+ apply bool_decide_spec in B;subst.
destruct(generic_binding_entry _ _ _ _ _ _ C H R)as(ls & rt & E & ->).
destruct(generic_binding_entry _ _ _ _ _ _ C H S)as(ls' & rt' & E' & ->).
destruct(entry_call_det _ _ _ _ _ _ _ _ _ E E')as(_ & <- & _);reflexivity.
+ apply andb_true_iff in H as[X T].
destruct(generic_binding_tail _ _ _ _ _ _ _ C X R)as(d & ls1 & rt1 & v1 & z & E & A & M).
destruct(generic_binding_tail _ _ _ _ _ _ _ C X S)as(d' & ls2 & rt2 & v2 & z' & E' & A' & M').
destruct(entry_call_det _ _ _ _ _ _ _ _ _ E E')as(<- & <- & _).
rewrite A in A';injection A' as <- <-.
eapply IHp;[|exact T|exact M|exact M'];exact(eq_trans(evaluate_code_invariant _ _ _ _ A) C).
Qed.

Corollary quiet_generic_unique {F} op(s x y:state 64 F):
op=244 \/op=250 ->code s=guest_table ->
reached(function_body(opcode_decl op))s begin_generic x ->
reached(function_body(opcode_decl op))s begin_generic y ->x=y.
Proof.
intros O C;apply (unique_generic_sound (function_body(opcode_decl op)) s x y);[exact C|].
destruct generic_checks as(_ & _ & S & D);destruct O as[->| ->];[exact D|exact S].
Qed.
End Qz23ec.

Module Qz23ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy Qz23d0 Qz23ce Qz23b4 Qz15e Qz12c Qzd Qz257 Qz23ea Qzfaa Qz37d Qz136 Qzd9f Qz490 Qz23eb Qzfc5 Qz1d1 Qz1e Qz986 Qz2ef Qz23cc Qz23da Qz23ec Qz1d0 Qz769 Qz279 Qz23cb Qz23d9 Qz1db Qz1e3 Qzfce Qzf Qz982 Qzaf Qzb4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.

Lemma quiet_output_before {F} op(s t entry:state 64 F) ev rv:
(op=244 \/op=250) ->mapped s ->frame_record ev ->active_child s ev ->
placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return rv),t) ->
reached(function_body(opcode_decl op))s begin_generic entry ->
(forall z,evaluate(before_expansion(function_body(opcode_decl op)),s)=(None,z) ->
active_child z ev /\gas_cell z ev 32=gas_cell s ev 32) ->
output_fits_call entry ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R Watch.
destruct(copy_cells s ev Buf Arena (Range ev Ev))as(Len & Gas & Cap & Al & Roof).
set(cur:=load_table(memory s)ev 32)in *.
set(gas:=load_table(memory s)ev 64)in *.
destruct(returning_handler_quote op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(q & paid & endc & a & b & c & d & i & j & k & l & fee & delta & At & Off & Size & Pay & X & Body & OuterExit & Args & Ep & Lp & Fee & Limit & Capped & Fits).
destruct(paid_expansion_binding op paid endc rv fee delta Op (eq_trans(reached_code _ _ _ _ Pay)(proj1 M)) X Body)
as(site & en & closed & next & last & result & Site & Slots & Visit & Arg & Expand & After & Data & Loc & Tail & InnerExit & finish & Prefix & Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
destruct(expansion_at_paid op s site paid finish en _ Op (proj1 M) Pay Site eq_refl Prefix Snapshot)as(z & Cut & View).
destruct(Watch z Cut)as(A & Cell).
destruct(length_at_data z en ev cur (eq_sym View)(conj A (eq_trans Cell Len)))as(Active & L).
assert(Length:gas_cell next ev 32=panSem.Word(cur+delta)%w).
{ unfold gas_cell;rewrite(f_equal fst Data:memory next=memory closed).
exact(returned_expansion_length en closed ev cur delta result (path_mapped _ _ _ _ M Reach) Fr Active L Arg Expand). }
assert(Enext:active_child next ev).
{ unfold active_child;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(run_keeps_key _ _ (proj1 active_writer_table)(expand_body,en) (eq_trans(reached_code _ _ _ _ Reach)(proj1 M)) ltac:(vm_compute;reflexivity) _ _ Expand) Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(call_value a b c d)).
{ rewrite Loc,(Slots (strlit "out_start") ltac:(cbn;auto)),(Args (strlit "out_start") ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(call_value i j k l)).
{ rewrite Loc,(Slots (strlit "out_size") ltac:(cbn;auto)),(Args (strlit "out_size") ltac:(cbn;auto));exact Size. }
pose proof(reached_trans _ _ _ _ _ _ Pay After)as Later.
clear Site Args Visit Body;rename site into oldsite.
destruct(expanded_output_actuals op next last a b c d i j k l rv Op (eq_trans(reached_code _ _ _ _ Later)(proj1 M))O0 Z0 Tail)
as(site & fin & Visit & O & Z & E & Middle & Frame).
pose proof(reached_trans _ _ _ _ _ _ Later Visit)as Site.
assert(Actual:started_site(operand_suffix op)=DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix op)))(snd(started_parts(operand_suffix op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & started & final & z1 & Args & Look & Entry & Body & _ & TailRun).
pose proof Look as LocalLook.
rewrite(reached_code _ _ _ _ Site),(proj1 M)in Look.
destruct(generic_output_formals op site vs pc ls rt _ _ Op O Z Args Look)as(-> & Foff & Fsize).
pose proof(quiet_generic_unique op s _ entry Op (proj1 M) Entry R)as Back.
rewrite <-Back.
eexists _,_;refine(conj Foff(conj Fsize _)).
destruct(Frame ev Enext)as(Act & Keep).
assert(Same:gas_cell site ev 32=panSem.Word(cur+delta)%w).
{ unfold gas_cell;rewrite Keep;[exact Length|intro Eq;apply Qzb4.offset_equal in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }

change(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n(theWord(gas_cell site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qz23ed.

Module Qz23ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz238d Qz2331 Qz207e Qz2271 Qz238f Qz2263 Qz226a Qz1f5d Qz21c9 Qz1f71 Qzd77 Qz12c Qzd Qz13e3 Qz45e Qz200 Qz206 Qz136 Qzd9f Qz490 Qz26 Qz1bc3 Qzd6c Qz1ae7 Qz487 Qz1e Qz13b8 Qzfa Qz2ef Qz7ca Qz1d0 Qza0 Qz279 Qz1e3 Qzf Qz15 Qza01 Qzaf Qzb4.
Import Qz234a Qzf57 Qz23a9 Qz23a8 Qz2275 Qz2330 Qz23b2 Qz118b Qz1f5e Qz36a Qz13e1 Qz1b20.
Import Qz23a3 Qz23b3 Qz23a2 Qz20d2 Qz20d3.
Import Qz23ce Qz23e9 Qz23ed Qz23b4 Qz23b7 Qz23b8 Qz982 Qzfc5 BBCopy Qz1a0.
Import Qz21dc.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Apply the setup proof before inspecting the result of generic_call.
   In particular the stack and message slot are available on a real push. *)
Definition launch_setup (s:S):Prop:=
forall d op h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
(op=244 \/op=250) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\
executing_stack_state s ev rec /\executing_stack_state pre ev rec /\
gas_cell pre ev 112=gas_cell s ev 112 /\preserves_regions s pre bs tx msg fence first /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
launcher_state bs tx msg fence first pre /\
log_between pre ev rec /\
(exists tail root stack,current_chain pre ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
(exists hp,heap_ptr_at pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\paid_tables bs pl rows n bo arr tx log buf msg fence first pre) /\
(forall en t,reached(function_body(opcode_decl op))h begin_generic en ->
log_between en ev rec ->child_entry en t ev rec tail root stack ->active_switch en t ev rec tail) /\
(forall en t rv,copy_ready h ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return rv),t) ->
reached(function_body(opcode_decl op))h begin_generic en ->output_fits_call en ev)) /\
(forall t,switch_evidence pre t bs tx msg fence first ->launcher_state bs tx msg fence first t).

Lemma reached_launch_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->launcher_state bs tx msg fence first (dec_clock x) ->
log_ready x bs tx msg fence first ->launch_setup (dec_clock x).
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
Qzf57.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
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
- refine(launcher_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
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
exact(setup_switch (dec_clock x) pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev))
(proj1 Stack) Up Pres Handles Old).
Qed.
End Setup.
End Qz23ee.

Module Qz23ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23b7 Qzd Qz248 Qz30a Qz306 Qz1e Qz5d8 Qz2ef Qz633 Qz432 Qzc8c Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate.


Example start_heap_checks:
check_marks [] (function_body guestFn_frame_start)=true /\
writes_other_heap (function_body guestFn_frame_start)=true /\
excludes_site mem_init_mark after_memory_init (function_body guestFn_frame_start)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma child_heap_growth (s t:S) ev rec tail root stack hp stop:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->heap_ptr_at t stop ->
child_entry s t ev rec tail root stack ->w2n hp<=w2n stop.
Proof.
intros M H High End (entry & last & child & cr & cm & out & At & Run & Back & _ & _ &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & _).
assert(Start:allocated_through (w2n hp)(globals entry)).
{ exists hp;split;[exact(eq_trans (Keys _ (or_introl eq_refl)) H)|lia]. }
destruct start_heap_checks as(A & B & C).
destruct(returning_marked_heap_floor _ entry last _ out (proj1(path_mapped _ _ _ _ M At))
A B C Start Run)as(top & Ptr & Bound).
unfold heap_ptr_at in End;rewrite (f_equal snd Back:globals t=globals last),Ptr in End.
injection End as <-;lia.
Qed.
End Qz23ef.

Module Qz23f0.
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
Import Qz23ba Qz2203 Qz1a70 Qz1f5e Qz1681 Qz96 Qz1ce7 Qz1212 Qz1210 Qz11e9 Qz819 Qz848 Qz1a0 Qz118b Qz89e Qz9b.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Workspace writes below the block record do not touch the live rows. *)
Lemma record_word_floor (s:S) (bs tx msg hp:word 64):
w2n bs+80<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->
transaction_fields_after_record s tx ->
forall p,record_word s tx msg p ->w2n bs<=w2n p.
Proof.
intros BT TM Top Fields p [->|(spec & Kind & [->|(h & r & b & n & H & Slot & Row & Seg & Cell)])].
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Kind as[->| ->];cbn[record_offset];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(I:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn;tauto).
pose proof(Fields spec _ I Slot)as Low.
destruct Row as((_ & _ & _ & _ & _ & _ & _ & _ & (pos & next & live & slots & Lay & _)) & _).
pose proof(layout_segment_span _ _ _ _ _ _ _ _ _ b n Lay Seg)as(L & _).
unfold contained_word in Cell;lia.
Qed.

Lemma switch_heap_interval (s t:S) bs pl rows n bo arr tx log builder msg fence first hp stop:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->remaining_links s tx ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
switch_heap s t bs tx msg fence first.
Proof.
intros Ix Fields Marks H P Al Span BG TG D B Keep.
destruct(lookup_layout_exists s bs pl rows n bo arr tx log builder msg fence first Ix)
as(h & old & fresh & warm & L & _).
pose proof L as(Ptr & _ & _ & BT & TF & FM & Top & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- refine(layout_reservations s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L P Al Span BG TG D B _).
intros a A;exact(Keep a (lookup_layout_above_block s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
- split.
+ intros i I;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ refine(proj2(records_from_words s t tx msg hp stop H P (proj1 Span) D B _) Marks).
intros a W;exact(Keep a (record_word_floor s bs tx msg hp BT ltac:(lia) ltac:(lia) Fields a W)
(record_word_bound s tx msg hp H ltac:(lia) ltac:(lia) a W)).
Qed.
End Qz23f0.

Module Qz23f1.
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
Import Qz23ba Qz23b7 Qz23ef Qz23f0 Qz1f5e Qz12c Qzd Qz136 Qzd9f Qz1e Qz11e9 Qz2ef Qzee4 Qzee1 Qz1d0 Qza1 Qzf Qz982 Qz1a0 Qz118b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition startup_change (en t:S) (bs:word 64):Prop:=
exists entry last child cm cr out a hp,
reached begin_generic en(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),last) /\
memory_globals t=memory_globals last /\active_child entry child /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
gas_cell entry child 112=panSem.Word cm /\quiet_transfer entry cm /\
~quiet_start_case entry cm /\heap_ptr_at entry hp /\w2n hp<=scratchStart /\
w2n bs<=w2n a /\w2n a+8<=w2n hp /\memory last a<>memory entry a /\
FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs).

Lemma changed_on_startup (pre en t:S) bs pl rows n bo arr tx log builder msg fence first ev rec tail root stack:
mapped en ->memory_globals pre=memory_globals en ->memaddrs t=memaddrs pre ->be t=be pre ->
lookup_handles pre bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record pre tx ->remaining_links pre tx ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first ->
child_entry en t ev rec tail root stack ->~switch_heap pre t bs tx msg fence first ->
startup_change en t bs.
Proof.
intros M E D B Ix Fields Marks End Entry Bad.
pose proof(proj1(proj1 Ix))as(hp & _ & _ & _ & H & _ & Hi & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(proj1(proj1 End))as(stop & _ & _ & _ & P & Al & Max & _ & _ & _ & _ & _ & Bs' & Ts' & _).
assert(He:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite <-(f_equal snd E:globals pre=globals en);exact H).
pose proof(child_heap_growth en t ev rec tail root stack hp stop M He Hi P Entry)as Le.
destruct Entry as(entry & last & child & cr & cm & out & At & Run & Back & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low).
change(w2n hp<=scratchStart)in Hi.
assert(Change:exists a,w2n bs<=w2n a /\w2n a+8<=w2n hp /\memory last a<>memory entry a).
{ apply NNPP;intro No;apply Bad.
refine(switch_heap_interval pre t bs pl rows n bo arr tx log builder msg fence first hp stop
Ix Fields Marks H P Al (conj Le Max) (eq_trans Bs'(eq_sym Bs)) (eq_trans Ts'(eq_sym Ts)) D B _).
intros a A Hole;rewrite(f_equal fst Back:memory t=memory last),(f_equal fst E:memory pre=memory en),<-(Low a ltac:(lia)).
apply NNPP;intro N;apply No;exists a;auto. }
destruct Change as(a & A & Hole & Diff).
exists entry,last,child,cm,cr,out,a,hp.
refine(conj At(conj Run(conj Back(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Q _)))))))))).
split.
- intros(_ & addr & Slot & Miss);apply Diff.
pose proof(quiet_start_memory entry last child cm addr out (path_mapped _ _ _ _ M At)
Ev Ptr Q Slot Miss Run)as Eq.
now rewrite(f_equal fst Eq:memory last=memory entry).
- refine(conj(eq_trans (Keys _ (or_introl eq_refl)) He)(conj Hi(conj A(conj Hole(conj Diff _))))).
rewrite (Keys _ (or_intror(or_introl eq_refl))),<-(f_equal snd E:globals pre=globals en).
exact Bs.
Qed.
End Qz23f1.

Module Qz23f2.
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
Import Qz23ba Qz23b7 Qz23ef Qz23f0 Qz1f5e Qz12c Qzd Qz136 Qzd9f Qz1e Qz11e9 Qz2ef Qzee4 Qzee1 Qz1d0 Qza1 Qzf Qz982 Qz1a0 Qz118b.
Import Qz23f1 Qz1d43 Qz1d07 Qz377 Qzda6 Qz15 Qz26 Qz1e3 Qz769 Qz490 Qz96.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma startup_safe input ctxt s0 k op h en t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
reached (function_body(opcode_decl op)) h begin_generic en ->
~startup_change en t bs.
Proof.
intros D Site Op Path (entry & last & child & cm & cr & out & a & hp & At & Run & _ &
Active & Cur & Fr & Lo & Gap & Ptr & Q & _ & Hp & Hi & Above & Below & Diff & Name).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Root (or_introl eq_refl))as Empty.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(initialized_interval_word input ctxt s0 k (opcode_decl op) h entry child bs hp a
D Site Kind Reach Active Fr Name Hp Hi Above Below)as Keep.
apply Diff.
assert(Link:load_table(memory entry)child 112=cm).
{ unfold load_table;unfold gas_cell in Ptr;rewrite Ptr;reflexivity. }
refine(quiet_start_word_at entry last child cr out a (path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz23f2.

Module Qz23f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2311 Qzd Qzb Qz1cca Qz200 Qz206 Qz203 Qzc4 Qz490 Qz1cc3 Qz1e Qzfa Qzeb Qz1928 Qz1d0 Qza0 Qz1930 Qzf Qz6f.
Import Qz23b7 Qz1c59 Qz36a Qz12c Qz2ef Qz23a7 Qz23a3 Qz13e3 Qzaf Qz1e3 Qz23b3 Qz23ee Qz233a Qz2330 Qz2339 Qz279 Qz982 Qzf69 Qz1c53 Qz487 Qza1.
Import Qz2335 Qzd9f.
Import Qz23ba Qz23b8 Qz20b2 Qz23b4 BBCopy Qzf7a.
Import Qz23f1 Qz121d Qz11e9 Qzd77.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




(* A quiet launcher can lose the joint invariant only after a real
   child switch. Keep the actual prefix, entry and exit for that proof. *)
Definition switch_gap bs tx msg fence first (y:S) op (h t:S) (r:option(result 64)):Prop:=
let body:=function_body(opcode_decl op) in
launcher_state bs tx msg fence first h /\~launcher_state bs tx msg fence first t /\
((op=244 \/op=250) ->
exists value pre en mid,r=Some(panSem.Return value) /\
evaluate(started_prefix body,h)=(None,pre) /\memory_globals pre=memory_globals en /\
reached body h begin_generic en /\quiet_generic_arguments en /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame y=state_frame mid /\prefix_ready bs tx msg fence first en /\
~launcher_state bs tx msg fence first mid /\~switch_evidence pre mid bs tx msg fence first /\
exists ev rec tail root stack pm,gas_cell en ev 112=panSem.Word pm /\quiet_recipient en ev pm /\
executing_stack_state en ev rec /\current_chain pre ev rec tail /\
child_entry en mid ev rec tail root stack /\
active_switch en mid ev rec tail /\output_fits_call en ev /\
~switch_heap pre mid bs tx msg fence first /\done_word mid /\startup_change en mid bs).

Lemma launch_switch (origin s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->metered_head origin ->state_frame s=state_frame origin ->
lookup_handles y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->(forall en,reached frame_iteration s begin_generic en ->guest_arenas en) ->
launch_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler s y (handler_gap bs tx msg fence first y) ->
launch_handler s y (switch_gap bs tx msg fence first y).
Proof.
intros M Meter Tick Post Arenas Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Bad & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Old(conj Bad _));intro Op.
assert(Ready:forall pre result,evaluate(started_prefix(function_body(opcode_decl(w2n b))),h)=(result,pre) ->
launch_flow result ->prefix_ready bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)
as(ev & rec & Fr & Sep & _ & Stack & _ & _ & _ & New & _).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct(Gap Op)as[(v & Ret & pre & en & mid & flag & Pre & Data & R & Call & Recipient & Args & Loss)|
(exn & _ & [(Early & Fail)|(pre & en & mid & Pre & _ & _ & _ & _ & _ & Fail)])].
- destruct Loss as[Fail|(-> & Eq & Good & Lost)];[exact(False_rect _ (Fail(Ready _ _ Pre Logic.I)))|].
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
exists v,pre,en,mid;refine(conj Ret(conj Pre(conj Data(conj R(conj Args(conj Call(conj Eq(conj Good (conj Lost(conj (fun Sw=>Lost(Recover mid Sw)) _)))))))))).
assert(Ev:active_child h ev).
{ change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm & Ptr & To).
assert(Pm:gas_cell en ev 112=panSem.Word pm).
{ unfold gas_cell in Slot,Ptr |- *;rewrite <-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v (proj1(meter_ranges origin h Meter (eq_trans E Tick))) (eq_trans Run (f_equal (fun a=>(a,t)) Ret)) R)as Fits.
exists ev,rec,tail,root,stack,pm.
refine(conj Pm(conj To(conj St(conj Chain(conj Entry(conj Active(conj Fits _))))))).
assert(BadHeap:~switch_heap pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(quiet_switch_evidence pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep
(proj1(proj1 Good)ev (proj1(proj1 St))) Pm To Active Fits Heap). }
split;[exact BadHeap|].
destruct(evaluate_invariants _ _ _ _ Pre)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Call)as(D1 & _ & B1 & _).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qze0d.reached_byte_order _ _ _ _ R). }
split.
+ exact(quiet_child_done pre en mid ev rec tail root stack bs tx msg fence first hp
(path_mapped _ _ _ _ M Here) Data D B Hp Tx Msg Hi Marks Entry BadHeap).
+ exact(changed_on_startup pre en mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
ev rec tail root stack (path_mapped _ _ _ _ M Here) Data D B IxPre OrderPre Marks
(indexed_handles_frame y mid _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) Post) Entry BadHeap).
- exfalso;exact(Fail(Ready _ _ Early eq_refl)).
- exfalso;exact(Fail(Ready _ _ Pre Logic.I)).
Qed.

Import Qz23f2 Qz15.

Definition remaining_launch bs tx msg fence first y op h t r :=
(op=240 \/op=245 \/op=241 \/op=242) /\handler_gap bs tx msg fence first y op h t r.

Lemma exclude_quiet_launch input ctxt s0 k (s y:S) bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) frame_iteration s ->
launch_handler s y (switch_gap bs tx msg fence first y) ->
launch_handler s y (remaining_launch bs tx msg fence first y).
Proof.
intros D Iter (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Bad & Gap) & End).
assert(NotQuiet:~(w2n b=244 \/w2n b=250)).
{ intro Q.
destruct(Gap Q)as(v & pre & en & mid & _ & _ & _ & R & _ & _ & _ & _ & _ & _ &
ev & rec & tail & root & stack & pm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Change).
exact(startup_safe input ctxt s0 k (w2n b) h en mid bs D
(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path)) Q R Change). }
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
split;[clear - Kind NotQuiet;lia|].
refine(conj Old(conj Bad _));intro Q;exact(False_rect _ (NotQuiet Q)).
Qed.
End Qz23f3.

Module Qz23f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23e3 Qz23e5 Qz2334 Qz2330 Qz2333 Qz207e Qz23e7 Qz23e8 Qz2339 Qz1cbe Qzd Qz200 Qze0d Qz24e Qz1cc4 Qz1cc0 Qz1cc1 Qz1d1 Qz1e Qzfa Qz2ef Qz1d0 Qza0 Qza1 Qzf Qz982 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Section Gap.
Context (bs tx msg fence first:word 64).
Local Abbreviation L:=(launcher_state bs tx msg fence first).
Local Abbreviation Ready:=(prefix_ready bs tx msg fence first).

Definition paid_gap (f:decl 64) (h t:S) (r:option(result 64)):Prop:=
let body:=function_body f in let prefix:=before_mark funds_mark body in
(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/
(exists pre,evaluate(prefix,h)=(None,pre) /\
(~Ready pre \/exists u target ev,caller_path funds_mark target u body h /\
memory_globals pre=memory_globals u /\Ready u /\paid_entry f h u t ev r)).

Lemma paid_gap_at (start h t y:S) f r pl rows n bo arr log buf address lo:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
evaluate(function_body f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(frame_error_call,z)=(None,v) /\state_frame y=state_frame v)) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(function_body f)h begin_generic en ->guest_arenas en) ->
~L t ->~L y ->paid_gap f h t r.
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
pose proof(prefix_ready_data bs tx msg fence first pre u Data
(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)) Ok)as New.
destruct New as(Old & ev & rec & Fr & Gap & Stack).
exists u,target,ev;refine(conj Path(conj Data(conj (conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack))))) _))).
assert(No:~local_refund ev rec u last).
{ intro W;apply Bad.
destruct End as[(v & _ & Eq)|(ex & z & v & _ & Z & Err & Catch & Fin)].
- exact(refund_launcher start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post (proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))
(refund_join ev rec u last y W(refund_equal ev rec last y (eq_trans Eq Exit)(proj1(proj1 W)))) Old).
- exact(paid_refund_caught start y bs pl rows n bo arr tx log buf address msg fence first lo Post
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

Import Qz23f3 Qz233a Qz490 Qz206 Qz1e3.

Definition paid_or_create bs tx msg fence first y op h t r:=
remaining_launch bs tx msg fence first y op h t r /\
((op=241 \/op=242) ->paid_gap bs tx msg fence first (opcode_decl op) h t r).

Lemma paid_or_create_at (start s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached frame_iteration s begin_generic en ->guest_arenas en) ->
~launcher_state bs tx msg fence first y ->
launch_handler s y (remaining_launch bs tx msg fence first y) ->
launch_handler s y (paid_or_create bs tx msg fence first y).
Proof.
intros M Post Arena Bad (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & Gap & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Gap _) End))))))))).
intro Op.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as At.
refine(paid_gap_at bs tx msg fence first start h t y (opcode_decl(w2n b)) r pl rows n bo arr log buf address lo
_ (path_mapped _ _ _ _ M At) Run End Post (fun en R=>Arena en(reached_trans _ _ _ _ _ _ At R))
(proj1(proj2(proj2 Gap))) Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qz23f4.

Module Qz23f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21dd Qz23b7 Qz21db Qz2330 Qz20d3 Qz20d2 Qz23a3 Qz23c2 Qz207e Qz23d5 Qz23c0 Qz21e3 Qz2275 Qz2349 Qz23c1 Qz21dc Qz23bf Qz2263 Qz23b2 Qz1f5d Qz21c9 Qz23b3 Qz1f5e Qz1f71 Qzd77 Qz1cbe Qz12c Qzd Qz13e3 Qz45e Qz200 Qz206 Qz136 Qz36a Qz24e Qzd9f Qz490 Qz26 Qz1bc3 Qzd6c Qz1ae7 Qz487 Qzf57 Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qza01 Qz1a0 Qz118b Qzaf.
Import Qz1197 Qz23d2 Qz23dc Qz23d6 Qz23cc BBCopy Qz1d1 Qzfc5.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.


Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition paid_setup (s:S):Prop:=
forall d op h pre r,
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
(op=241 \/op=242) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(before_mark funds_mark(function_body(opcode_decl op)),h)=(r,pre) ->
launch_flow r ->
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\
executing_stack_state s ev rec /\executing_stack_state pre ev rec /\
gas_cell pre ev 112=gas_cell s ev 112 /\preserves_regions s pre bs tx msg fence first /\
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
launcher_state bs tx msg fence first pre /\
(funds_input h pre ev /\indexed_transfer_tables pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\log_between pre ev rec /\
(exists tail root stack,current_chain pre ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
(exists hp,heap_ptr_at pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\paid_tables bs pl rows n bo arr tx log buf msg fence first pre)) /\
(forall target u t rv,caller_path funds_mark target u(function_body(opcode_decl op))h ->
evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return rv),t) ->
paid_output_ready u ev) /\
(forall t,switch_evidence pre t bs tx msg fence first ->launcher_state bs tx msg fence first t).

Lemma reached_paid_setup input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
guest_arenas x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
transaction_fields_after_record x tx ->launcher_state bs tx msg fence first (dec_clock x) ->
log_ready x bs tx msg fence first ->
(forall h,state_frame h=state_frame x ->copy_ready h) ->paid_setup (dec_clock x).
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
Qzf57.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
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
apply(reduce_paid_sender (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(paid_accounts_only (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(reduce_paid_price (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
destruct(paid_joint (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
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
- refine(launcher_local (dec_clock x) pre ev rec tail root stack bs tx msg fence first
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
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first.
exact(conj Tables(conj Journal(located_current_key (dec_clock x) h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High)))). }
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
exact(setup_switch (dec_clock x) pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill)) Nest (proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (reserved_log_transfer x (dec_clock x) _ _ _ _ _ _ eq_refl (Logs ev Ev))
(proj1 Stack) Up Pres Handles Old).
Qed.
End Setup.
End Qz23f5.

Module Qz23f6.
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
Import Qz23b7 Qz23a7 Qz21d9 Qz23a3 Qz1f63 Qz12c Qzd Qz13e3 Qz136 Qz36a Qzd9f Qz1e Qz13b8 Qz1c59 Qz7ca Qz1b4a Qz375 Qz1d0 Qza14 Qza0 Qza1 Qz1e3 Qzf Qz1197 Qz15 Qz982 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma paid_opening (pre en mid:S) ev rec tail root stack:
mapped en ->guest_arenas en ->memory_globals en=memory_globals pre ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state pre ev rec ->
current_chain pre ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
log_between pre ev rec ->launch_rows en ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
child_entry_mode false en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(executing_stack_data pre en ev rec Data Stack)as St.
assert(L:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite (f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (f_equal fst Data) (proj2(proj2 Chain))))). }
exact(child_entry_mode_at false en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(reached_message_site_mode false en mid ev rec (proj1 M) Arena Fr Sep St L Logic.I Gen) Rows).
Qed.

Lemma paid_prologue_word input ctxt s0 k lower (entry en:S) cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start (function_body guestFn_frame_start) entry ->
lower<=clock(snd(evaluate(function_body guestFn_frame_start,entry))) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->start_mode false entry child cr msg ->
reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
forall a,w2n cr<=w2n a ->transfer_call_frame en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo (Rows & Order & _) R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(reached_return_time _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
refine(nested_transfer_frame input ctxt s0 k lower en r last child msg D U P
(reached_trans _ _ _ _ _ _ At R) Body ltac:(lia) _ Fr _ _ a ltac:(lia) _).
- change(active_child(state_frame en)child);now rewrite F.
- change(gas_cell(state_frame en)child 112=panSem.Word msg);now rewrite F.
- destruct Rows as(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
Tables & Journal & From & To & A & B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
+ exact(indexed_transfer_tables_same_data entry en _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) F)
(f_equal memaddrs F)(f_equal be F) Tables).
+ unfold gas_cell;rewrite(f_equal globals F:globals en=globals entry),(f_equal memory F:memory en=memory entry);auto.
- rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Qz23f6.

Module Qz23f7.
Import Qz30f Qz2ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b47 Qz1b4d Qz13c3 Qz1b4a Qz375 Qz15 Qz1dd Qz1d0 Qz1029 Qz174f Qz342 Qzda0 Qz257 Qz1e3 Qz1265 Qz1e Qzd Qzf Qz136.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Import Qz1b78 Qz1b4b Qz1c5e Qzd9f Qz96 Qz12dc Qz16ca Qz95a Qz1c62 Qz970 Qz13c4 Qz959 Qz257.
Import lemmas.

Theorem paid_emitter_band input ctxt s0 k p q x args b ls rt ev floor addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz15.entry_call start prologue p ->active_child p ev ->
frame_record ev ->scratchStart<=w2n floor ->scratchStart<=w2n addr ->(w2n addr<=w2n floor \/w2n ev<=w2n addr) ->
(forall site caller actual,reached prologue p site caller ->calls_here site(strlit "emit_transfer_log")actual ->
fresh_logs_above caller ev floor) ->
reached prologue p q x ->calls_here q(strlit "emit_transfer_log")args ->
entry_call x(strlit "emit_transfer_log")args b ls rt ->invocation_cell_post addr x b ls.
Proof.
intros D start C Root Ev Fr Low Scratch Above Live At Here Enter.
pose proof(path_code _ _ C _ _ Root)as Cp.
refine(initialized_transfer_log_frame input ctxt s0 k prologue p q x args b ls rt addr D Root At Here (path_code _ _ Cp _ _ At) Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(quiet_call_finishes_as_return u t _ _ _ _ _ r Cu ProofBatch0083.Qz1c62.append_quiet Entry Run Flow)as(value & ->).
destruct(prologue_append_has_reached_emitter p u site xs Cp Visit Called)as(pr & caller & actual & locs & sh & Before & _ & Call & E & Inner).
set(en:=set_locals locs(dec_clock caller))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:fresh_logs_above en ev floor)by exact(Live pr caller actual Before Call).
destruct(emitter_append_live input ctxt s0 k en u site xs ev floor D C (reached_trans _ _ _ _ _ _ Root To) Fr Fresh Low Inner Called)
as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
destruct(ProofBatch0083.Qz1c62.append_arguments_at_prologue p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) Visit))as Key.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0081.Qz1b78.decl eq_refl eq_refl)as(w & -> & Read & Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0081.Qz1b78.decl eq_refl eq_refl)as(log & _ & _ & Log).
apply(append_with_spare_slot (set_locals als(dec_clock u))t ev log l data (n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity) Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.

Import Qza0 Qz95b.
Import Qz483 Qz13c3 Qz1029.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b83 Qz1c63 Qz1c5e Qz786 Qz375 Qz13c4 Qz136 Qz96 Qz15 Qz1dd Qz1d0 Qz30f Qz1e3 Qz1b4a Qzd9f Qzf Qzd Qz1e Qz489.

(* The emitter's first append has spare capacity. Its reached writer frame follows
   from the same move_ether footprint used for the prologue's direct move call. *)
Theorem paid_prologue_band input ctxt s0 k p z outcome child floor a lower :
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
let start := set_clock k s0 in
reached Qz15.entry_call start prologue p ->
active_child p child -> frame_record child -> fresh_logs_above p child floor ->
scratchStart <= w2n floor -> w2n floor < w2n child -> scratchStart <= w2n a ->
(w2n a <= w2n floor \/ w2n child <= w2n a) ->
evaluate (prologue,p) = (outcome,z) -> finish_or_error outcome -> lower <= clock z ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "move_ether") args ->
Qz1d0.entry_call x (strlit "move_ether") args b ls rt ->
evaluate (b,set_locals ls (dec_clock x)) = (r,y) -> finish_or_error r -> lower <= clock y ->
forall w, (w=a \/ w2n floor < w2n w) -> memory y w = memory x w) ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "run_precompile") args ->
Qz1d0.entry_call x (strlit "run_precompile") args b ls rt ->
evaluate (b,set_locals ls (dec_clock x)) = (r,y) -> finish_or_error r -> lower <= clock y ->
memory y a = memory x a) ->
memory z a = memory p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert (Code : code start = guest_table) by exact (evaluate_decls_functions _ guestAst s0 D).
assert (AtEmitter : forall site x args, reached prologue p site x ->
calls_here site (strlit "emit_transfer_log") args -> fresh_logs_above x child floor).
{ intros site x args At Call.
apply (fresh_log_fields_memory_frame p x child floor Record Fresh).
intros w Later.
refine (returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run; exact Clock.
- intros. eapply Move; try eassumption; now right. }
apply (prologue_writer_cell p z a lower outcome (path_code _ _ Code _ _ Root) Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold prologue_mutates, prologue_writers in Writer.
cbn [existsb] in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as [W | [W | [W | W]]]; try discriminate W;
apply bool_decide_spec in W; subst f.
- exact (Move site x args b ls rt r y At Call Entry Eval Good Time a (or_introl eq_refl)).
- exact (paid_emitter_band input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
- exact (Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.
End Qz23f7.

Module Qz23f8.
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
Import Qz23b7 Qz21d7 Qz23a3 Qz23b4 Qz21d3 Qz23a2 Qz23b3 Qz12c Qzd Qz2e6 Qz13e1 Qz13e2 Qz96 Qz136 Qz36a Qzd9f Qz26 Qz3c6 Qz377 Qz1cba Qz1e Qz2ef Qzee1 Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qz1d01 Qz1b3b Qz363 Qz982 Qz122d Qzb4.
Import Qz23f6 Qz23f7 Qz13c3 Qz255 Qz2d0 Qz7ca Qz375 Qz1b4a Qz1b99 Qz6f Qzda0 Qzb Qz257 Qz37d Qz125c Qz78f Qz1ba1 Qz1ba0 Qz1dd Qz30f.
Import Qz483 Qz95b Qz23b8 Qz489.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if a precompile has run and marked the new frame done, the
   suspended frames and the links of the active record are observable. *)
Lemma paid_start_links input ctxt s0 k lower (s t:S) child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz15.entry_call (set_clock k s0) lower ->
saved_pair_words Qz15.entry_call (set_clock k s0) lower ->
lower<=clock t ->
reached Qz15.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell s child 112=panSem.Word msg ->start_mode false s child cr msg ->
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
exact(paid_prologue_word input ctxt s0 k lower s en cr child msg D U P R
ltac:(rewrite Run;exact Time) Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia) site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=guest_table)by exact(path_code _ _ Ce _ _ AtY).
assert(Target:b=precompile_dispatch)by(rewrite(Qz125c.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt child a o v D
(Qz1e3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good). }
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

Theorem paid_child_started input ctxt s0 k lower (s t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz15.entry_call (set_clock k s0) lower ->
saved_pair_words Qz15.entry_call (set_clock k s0) lower ->
lower<=clock t ->evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reached Qz15.entry_call (set_clock k s0) begin_generic s ->
frame_record ev ->w2n rec+104<=w2n ev ->log_between s ev rec ->
child_entry_mode false s t ev rec tail root stack ->active_switch s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log (entry & final & child & cr & msg & out & At & Run & End & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & Args & _ & _ & _ & _ & Tag & Chain & Nest & Up & Output & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(paid_start_links input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia)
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
End Qz23f8.

Module Qz23f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21d9 Qz21db Qz21da Qz233a Qz2330 Qz1f60 Qz23f4 Qz23f5 Qz2339 Qz23f3 Qz23b3 Qz1cbe Qzd Qz24e Qzd9f Qz490 Qz1d1 Qz1e Qzfa Qz2ef Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz982.
Import Qz23a3 Qz23f8 Qz23f6 Qz23b8 Qz23b7 Qz7ca Qzaf Qz206 Qz15 Qza14 Qz36a Qz12c Qz13e3.
Import Qz23d6 Qz23b4.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition actual_launch bs tx msg fence first y op (h t:S) r:Prop:=
let body:=function_body(opcode_decl op) in
remaining_launch bs tx msg fence first y op h t r /\
((op=241 \/op=242) ->
exists pre u target ev en mid value,
evaluate(before_mark funds_mark body,h)=(None,pre) /\
caller_path funds_mark target u body h /\memory_globals pre=memory_globals u /\
prefix_ready bs tx msg fence first u /\r=Some(panSem.Return value) /\
reached body h begin_generic en /\active_child en ev /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame t=state_frame mid /\state_frame y=state_frame mid /\
paid_addresses u en /\(paid_output_ready u ev ->output_fits_call en ev) /\launch_rows en /\
(exists rec tail root stack,current_chain pre ev rec tail /\
child_entry_mode false en mid ev rec tail root stack /\active_switch en mid ev rec tail) /\
~switch_evidence pre mid bs tx msg fence first).

Lemma actual_launch_at input ctxt s0 k lower (s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_iteration s ->
lower<=clock(snd(evaluate(frame_iteration,s))) ->
(forall en,reached frame_iteration s begin_generic en ->guest_arenas en) ->
mapped s ->paid_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler s y (paid_or_create bs tx msg fence first y) ->
launch_handler s y (actual_launch bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj Rest _) End))))))))).
intro Op.
destruct(Gap Op)as[(ex & Early & Bad)|(pre & Exec & Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)
as(ev & rec & _ & _ & _ & _ & _ & _ & _ & Now & _);exact(False_rect _ (Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(ev & rec & Fr & Sep & Old & Stack & _ & _ & _ & Now & (Input & _) & Log & (tail & root & stack & Chain & Nest & _) & _ & Recover).
destruct Cases as[NotReady|(u & target & e & Origin & Data & Ready & en & mid & value &
Ret & Reach & Act & Eq & Gen & Out & Addresses & Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:state_frame y=state_frame mid).
{ destruct End as[(v & _ & F)|(ex & z & v & Err & _)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq
(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:launch_rows en).
{ refine(handler_launch_rows _ _ _ _ _ _ Exec Reach Data (eq_trans Eq(eq_sym Data)) Addresses _).
refine(funds_input_rows h pre u ev (opcode_decl(w2n b)) target _ (path_mapped _ _ _ _ M
(reached_trans _ _ _ _ _ _ Site Path)) Fr _ Origin Input).
+ destruct Op as[->| ->];[now left|now right].
+ change(active_child(state_frame h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:active_child en ev).
{ unfold active_child;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold active_child in Act,A;rewrite A in Act;injection Act as <-.
pose proof(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(paid_opening pre en mid ev rec tail root stack (path_mapped _ _ _ _ M R) (Arenas en R)
Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(reached_return_time _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(paid_child_started input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)
Gen (reached_trans _ _ _ _ _ _ Iter R) Fr Sep _ Opened).
unfold log_between,gas_cell;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj1(proj2(proj2 Rest))).
exact(launcher_same bs tx msg fence first mid t Out (Recover mid Sw)).
Qed.
End Qz23f9.

Module Qz23fa.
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
Import Qzf76 Qz23b8 Qz23b7 Qz2330 Qz23b4 Qz21e3 Qz2335 Qz23b9 Qz233d Qz1a70 Qz23a2 Qz23b3 Qz1f5e Qz12c Qzf7b Qz96 Qz136 Qz36a Qz1e Qz2ef Qza1 Qz196e Qz1a68 Qzf Qzf7a Qz1a0.
Import Qz23ba Qz21d9 Qz21dc Qzd9f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The paid transfer already validated the recipient against the block
   state named by bs. Identify it using the unchanged global binding. *)
Lemma paid_switch_evidence (pre en t:S) ev rec tail bs pl rows n bo arr tx log buf msg fence first:
memory_globals pre=memory_globals en ->current_chain pre ev rec tail ->
paid_tables bs pl rows n bo arr tx log buf msg fence first pre ->launch_rows en ->
active_switch en t ev rec tail ->output_fits_call en ev ->
switch_heap pre t bs tx msg fence first ->switch_evidence pre t bs tx msg fence first.
Proof.
intros Data Chain Tables
(bs' & pl' & rows' & n' & bo' & arr' & tx' & log' & builder & anchor & fence' & first' &
sender & recipient & Index & Journal & From & To & _ & Key)
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits (Pres & Msg & Marks).
destruct(proj1(proj1(proj1 Tables)))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(proj1 Index)as(hp' & old' & fresh' & warm' & _ & _ & _ & _ & _ & _ & _ & _ & Other & _).
rewrite(f_equal snd Data:globals pre=globals en),Other in Bs;injection Bs as ->.
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj (Out Fits)(conj _ _)))))))).
- unfold upper_switch,above_active_frame,record_words,gas_cell.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj (proj2(Args sender recipient From To))(conj Key(or_intror _)))).
rewrite frame_slot_offset by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End Qz23fa.

Module Qz23fb.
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
Import Qz23ba Qz21d9 Qz21d7 Qzd6e Qz12c Qzd Qz257 Qz96 Qz118c Qz9af Qz1eda Qz1e Qz1d0 Qza1 Qz196e Qz1a68 Qzf Qz1197 Qz982 Qz1a0 Qzdfe Qz89e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



(* The launch witness existentially hides its table names. Use it only
   for the sender and recipient. Transport the caller's own table group. *)
Lemma paid_entry_tables (pre en entry:S) cm bs pl rows n bo arr tx log builder msg fence first:
mapped en ->memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->launch_rows en ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
switch_heap pre entry bs tx msg fence first /\
indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
exists sender recipient,gas_cell entry cm 16=panSem.Word sender /\gas_cell entry cm 32=panSem.Word recipient /\
separated_block_account_key bs sender /\separated_block_account_key bs recipient.
Proof.
intros M E D B Reach Keys Low Args
(bs' & pl' & rows' & n' & bo' & arr' & tx' & log' & builder' & anchor & fence' & first' &
sender & recipient & Index & _ & From & To & A & C)
(R & Ix & Fld & Links) J.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & Bs & _).
destruct(proj1 Index)as(hp' & old' & fresh' & warm' & _ & _ & _ & _ & _ & _ & _ & _ & Other & _).
rewrite <-(f_equal snd E:globals en=globals pre),Other in Bs;injection Bs as ->.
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
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[Qz89e.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ assert(Q:keeps_key(strlit "journal")after_init_name begin_generic=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 M) Q Reach)),
(f_equal snd E:globals en=globals pre);exact J.
+ destruct(Args sender recipient From To)as(Snd & Rec).
exists sender,recipient;auto.
Qed.
End Qz23fb.

Module Qz23fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e81 Qz1f62 Qz23ba Qz2295 Qz2288 Qz1f63 Qz228d Qz1518 Qzd6e Qz12c Qzd Qz257 Qz45f Qz12dc Qz96 Qz136 Qze0d Qz342 Qzd9f Qz26 Qz9af Qz1eda Qzd6c Qzd1b Qzd02 Qz9b0 Qz483 Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz36b Qz9fa Qz95a Qz375 Qz1ee3 Qz1dd Qz30f Qz1dcb Qz1d0 Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01 Qz84f Qz89e.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem nested_transfer_switch input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz1d0.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder anchor fence first /\
switch_heap en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f62.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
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
destruct(ProofBatch0089.Qz1f63.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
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
destruct(covered_move input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as(Tables & Cov).
split;[exact Tables|].
split.
- intros owns R.
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
exact(proj1(proj2(transfer_trans en m t block tx anchor fence first Pre Cov) owns R)).
- split.
+ intros i I.
assert(Cell:contained_word anchor 176 (anchor+n2w i)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold gas_cell;rewrite <-(f_equal fst Same:memory m=memory en).
exact(proj2(initialized_move_message input ctxt s0 k m t v lower _ block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0) Cell)).
+ destruct Tables as(_ & _ & _ & Fields).
split;apply Fields;cbn[Qz89e.tx_rows List.In];tauto.
Qed.
End Qz23fc.

Module Qz23fd.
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
Import Qz23ba Qz21d9 Qz21d7 Qzd6e Qz12c Qzd Qz257 Qz96 Qz118c Qz9af Qz1eda Qz1e Qz1d0 Qza1 Qz196e Qz1a68 Qzf Qz1197 Qz982 Qz1a0 Qzdfe Qz89e.
Import Qz2ef Qz26 Qzd77 Qz23fb Qz23fc Qz1a70 Qz136 Qz483 Qz7ca Qz375 Qza0 Qz30f Qz1e3 Qz15 Qze0d Qzd9f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Definition paid_heap_at (x:S):Prop:=Tables x /\Heap x.

Lemma paid_heap_frame (x y:S):
state_frame y=state_frame x ->paid_heap_at x ->paid_heap_at y.
Proof.
intros E (Tx & R & K & Links).
pose proof(indexed_transfer_tables_same_data x y _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E) Tx)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(preserve_reservations_frame x y _ _ _ _ _ E owns (R owns Init)).
- split.
+ intros i I;unfold gas_cell;rewrite(f_equal memory E:memory y=memory x);exact(K i I).
+ destruct Ty as(_ & _ & _ & Fields);split;apply Fields;cbn[Qz89e.tx_rows List.In];tauto.
Qed.

Lemma paid_prologue_tables input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->launch_rows en ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
paid_heap_at p /\
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz1d0.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
paid_heap_at t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(nested_transfer_switch input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) A C site s args body ls rt
Reach Here Enter outcome t Run Good)as(Tt & Rt & Kt & Lt).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
End Prologue.
End Qz23fd.

Module Qz23fe.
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
Import Qz23ba Qz21d9 Qz21d7 Qzd6e Qz12c Qzd Qz257 Qz118c Qz9af Qz1eda Qz1e Qz1d0 Qza1 Qz196e Qz1a68 Qzf Qz1197 Qz982 Qz1a0 Qz89e.
Import Qz2ef Qz26 Qzd77 Qz23fb Qz23fc Qz1a70 Qz136 Qz483 Qz7ca Qz375 Qza0 Qz30f Qz1e3 Qz15 Qze0d Qzd9f.
Import Qz23fd Qz2200 Qz2202 Qz13c3 Qz258 Qz1ac2 Qz1af3 Qzdfe Qz96.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_heap_growth (x y:S) hp stop:
Ready x ->table_heap_frame x y hp stop ->Ready y.
Proof.
intros ((R & Ix & Fld & Links) & Own & K & _) Frame.
pose proof(indexed_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop R Ix Fld Links Frame)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(owning_heap_frame x y _ _ _ _ _ _ _ _ (Own owns Init) Frame).
- split.
+ intros i I;rewrite <-(K i I).
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Size & High & _).
destruct Frame as[H _ _ _ _ _ _ _ W].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Ty as(_ & _ & _ & Fields);split;apply Fields;cbn[Qz89e.tx_rows List.In];tauto.
Qed.

Lemma paid_emit_tables input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Ready x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(paid_heap_growth x y hp top Init _).
constructor;first[assumption|idtac].
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
- intros a Low.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End Qz23fe.

Module Qz23ff.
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
Import Qz23ba Qz21d9 Qz21d7 Qzd6e Qz12c Qzd Qz257 Qz118c Qz9af Qz1eda Qz1e Qz1d0 Qza1 Qz196e Qz1a68 Qzf Qz1197 Qz982 Qz1a0 Qz89e.
Import Qz2ef Qz26 Qzd77 Qz23fb Qz23fc Qz1a70 Qz136 Qz483 Qz7ca Qz375 Qza0 Qz30f Qz1e3 Qz15 Qze0d Qzd9f.
Import Qz23fd Qz2200 Qz2202 Qz13c3 Qz258 Qz1ac2 Qz1af3 Qzdfe Qz96.
Import Qz362 Qz361 Qz1b3b Qzee5 Qz1b32 Qz374 Qz23fe Qz377 Qz2e8 Qz37d Qz18e Qz36c Qz1dd Qz2d0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Lemma paid_scratch_post (x y:S) ev rec:
Ready x ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,handler_outside ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
refine(paid_heap_growth pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R _).
constructor;first[assumption|idtac].
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma paid_start_post (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Ready z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first z before S0 (Keep en z _ Site Entry B Logic.I)).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(paid_scratch_post st u ev rec (paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(paid_scratch_post before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qz23ff.
