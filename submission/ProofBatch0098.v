From Candidate Require Import ProofBatch0089 ProofBatch0081 ProofBatch0006 ProofBatch0000 ProofBatch0078 ProofBatch0002 ProofBatch0044 ProofBatch0036 ProofBatch0007 ProofBatch0043 ProofBatch0030 ProofBatch0010 ProofBatch0057 ProofBatch0097 ProofBatch0095 ProofBatch0094 ProofBatch0088 ProofBatch0001 ProofBatch0064 ProofBatch0024 ProofBatch0021 ProofBatch0070 ProofBatch0004 ProofBatch0035 ProofBatch0022 ProofBatch0091 ProofBatch0034 ProofBatch0062 ProofBatch0053 ProofBatch0080 ProofBatch0054 ProofBatch0038 ProofBatch0011 ProofBatch0003 ProofBatch0058 ProofBatch0083 ProofBatch0014 ProofBatch0041 ProofBatch0012 ProofBatch0023 ProofBatch0042 ProofBatch0076 ProofBatch0065 ProofBatch0084 ProofBatch0055 ProofBatch0013 ProofBatch0063 ProofBatch0082 ProofBatch0056 ProofBatch0040 ProofBatch0025 ProofBatch0031 ProofBatch0029 ProofBatch0075 ProofBatch0066 ProofBatch0037 ProofBatch0051 ProofBatch0032 ProofBatch0005 ProofBatch0009 ProofBatch0026 ProofBatch0039 ProofBatch0027 ProofBatch0071 ProofBatch0059 ProofBatch0067 ProofBatch0092 ProofBatch0069 ProofBatch0028 ProofBatch0068 ProofBatch0060 ProofBatch0096 ProofBatch0073 ProofBatch0077 ProofBatch0085 ProofBatch0087 ProofBatch0052 ProofBatch0048 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qz2380.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3b Qz1f3c Qz1b56 Qzd4 Qz1b3c Qz3 Qz1 Qz19d2 Qz4a Qzde Qz8b1 Qz480 Qze0 Qz18 Qz872 Qz3d2 Qz5 Qz149 Qzd3 Qzf73.
Import Qz237f Qz2240 Qz223b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Definition sender_after_message op:=match funds_rest op with Dec _ _ _ q=>q|p=>p end.
Definition sender_after_target op:=match sender_after_message op with Dec _ _ _ q=>q|p=>p end.

Lemma sender_scan op:(op=241 \/op=242) ->
chain_clear sender_site 8(funds_setup op)=true /\
paid_chain 8(funds_setup op)=Some(funds_rest op) /\
scanned_to(masked_operand_name op)8(funds_setup op)false=true /\
funds_rest op=Dec(strlit "msg")One(frame_slot 112)(sender_after_message op) /\
spine_keeps(strlit "msg")sender_site(sender_after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma sender_targets:
spine_keeps(strlit "to")sender_site(sender_after_message 241)=true /\
sender_after_message 242=Dec(strlit "to")One from_target(sender_after_target 242) /\
spine_keeps(strlit "to")sender_site(sender_after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1f3d.
Definition sender_addresses {F}(h u:state 64 F) ev (op:N):Prop:=
exists pm to,gas_cell h ev 112=panSem.Word pm /\has_word u(strlit "msg")pm /\
has_word u(strlit "to")to /\
(op=241 \/(operand_safe ev(pm+n2w 32)%w ->gas_cell h pm 32=panSem.Word to)).

Theorem sender_addresses_at {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path sender_site tgt u(funds_setup op)h ->
sender_addresses h u ev op.
Proof.
intros Op M Fr Ev Path.
destruct(sender_scan op Op)as(Clean & Cut & Scan & Sh & KeepMsg).
destruct(marked_chain_frame sender_site ev (masked_operand_name op)tgt u 8 _ _ h false Cut Clean Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(gas_cell h ev 112)as[pm]eqn:Ptr.
assert(Cell:gas_cell z ev 112=panSem.Word pm)by(unfold gas_cell;rewrite Keep by exact(message_safe ev Fr);exact Ptr).
rewrite(frame_slot_read z ev 112 pm Ez (scalar_frame_access z ev 112 Mz Fr ltac:(lia) eq_refl) Cell)in Read.
injection Read as <-.
assert(Msg:has_word u(strlit "msg")pm)by(unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepMsg);apply lk_same).
destruct sender_targets as(KeepCall & Code & KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _ (or_introl eq_refl)))).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(rv & ReadTo & Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in *.
assert(Key:has_word x(strlit "msg")pm)by apply lk_same.
unfold from_target in ReadTo;cbn[eval]in ReadTo;rewrite(increment_eval _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as <-.
destruct(gas_cell z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _ (or_intror _)))).
+ unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Tail KeepCode),lk_same.
change(Some(Val(gas_cell z pm 32))=Some(ValWord to));now rewrite At.
+ intro Safe;unfold gas_cell in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End Qz2380.

Module Qz2381.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f3d Qz21b9 Qz1f3b Qz1b56 Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz1ebf Qze0 Qz18 Qz2c Qz5 Qz12ab Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21ba Qz2380 Qz223b Qz2240 Qz1f3c Qz31e Qz2ac Qz15ea Qz81 Qz479 Qz480 Qz1b3c.
Import extra.

Fixpoint binding_args (mark:prog 64->bool) (q:prog 64):option(list(exp 64)):=
if mark q then match q with DecCall _ _ _ args _=>Some args|_=>None end
else match q with
|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>binding_args mark b
|_=>None end.

Lemma binding_args_path {F} mark site (x h:state 64 F) q:
caller_path mark site x q h ->binding_args mark q=binding_args mark site.
Proof.
intros Path;induction Path;[reflexivity|..];cbn[binding_args];rewrite H;assumption.
Qed.

Lemma sender_argument op (h x:S) ev bs site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr.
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
End Qz2381.

Module Qz2382.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f3d Qz21b9 Qz1f3b Qz1b56 Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz1ebf Qze0 Qz18 Qz2c Qz5 Qz12ab Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21ba Qz2380 Qz223b Qz2240 Qz1f3c Qz31e Qz2ac Qz15ea Qz81 Qz479 Qz480 Qz1b3c.
Import extra.


Import Qz2375 Qz2381 Qzd3 Qz2c8 Qz2070 Qz44a Qz318 Qz55 Qz8c Qz3d2.
Definition account_mark(q:prog 64):bool:=
match q with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition account_bad:=Eval vm_compute in grow_bad account_mark [] 20.
Definition account_clear f:=negb(member_name account_bad f).
Example account_closed:forallb(excluded_entry account_mark account_clear)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Fixpoint preceding (q:prog 64):option(prog 64):=
if account_mark q then None else
match q with
|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>if account_mark b then Some q else preceding b
|_=>None end.

Definition account_site:=match preceding(creation_prefix false)with
|Some(Dec _ _ _ b)=>b|_=>panLang.Skip end.
Lemma account_shape:
checked_binding_spine account_mark account_clear(creation_prefix false)=true /\
preceding(creation_prefix false)=Some(Dec(strlit "msg")One(frame_slot 112)account_site) /\
account_mark account_site=true /\binding_args account_mark(creation_prefix false)=Some[from_target].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2382.

Module Qz2383.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f3d Qz21b9 Qz1f3b Qz1b56 Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz1ebf Qze0 Qz18 Qz2c Qz5 Qz12ab Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qz21ba Qz2380 Qz223b Qz2240 Qz1f3c Qz31e Qz2ac Qz15ea Qz81 Qz479 Qz480 Qz1b3c.
Import extra.


Import Qz2375 Qz2381 Qzd3 Qz2c8 Qz2070 Qz44a Qz318 Qz55 Qz8c Qz3d2.
Import Qz2382.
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
Qz81.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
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
End Qz2383.

Module Qz2384.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz21bf Qz2378 Qz237e Qz2244 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2351 Qz2381 Qz2240 Qz2238 Qz1f39 Qz8b7 Qz1b56 Qz3 Qz1 Qz1197 Qz44f Qz4a Qzde Qzfc Qz8b1 Qz480 Qz23 Qz1ebf Qzd52 Qz12bc Qz1aff Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1e Qz173 Qz63 Qz4f.
Import Qzd4.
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
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->target_location s ev msg bs ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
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
Import Qzf97 Qz3 Qz318 Qz2c8 Qz44a Qz4f9 Qzf96 Qz1c63 Qz81 Qz1cc Qze3 Qz5 Qzf73 Qz2072 Qz2070.
Import Qz223b Qz235c Qz235b Qz235d Qzf6e Qzf8a Qz15ea Qzfc Qz12e9 Qz872.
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
Import Qz2073 Qz3 Qz1 Qz318 Qzde Qz2c8 Qz12fd Qz44a Qz18 Qz872 Qz701 Qz12fe Qzf8a Qz2071 Qz1c63 Qz185 ReachKey Qz1c65 Qz81 Qz1cc Qze3 Qz5 Qzf73 Qz2072 Qz2070.
Import Qz2385 Qz223b Qz235b Qz2e9 Qz15ea Qz1c62 Qz4f5 Qzf97 Qzf6e Qz31e Qz54 Qz55 Qz7ca Qze1 Qz2ac.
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
apply(price_entry_data t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(Qz7ca.reached_byte_order _ _ _ _ At)|exact Jt].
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
Import Qz2386 Qz2385 Qz2243 Qz235c Qz235f Qz235d Qz2351 Qz2238 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qz1899 Qz188a Qz44f Qz4a Qzde Qz12fd Qzfc Qz480 Qz23 Qzf45 Qz1300 Qz18 Qzdf7 Qz12fe Qz2ac Qz5d5 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1cbf Qz1e Qzf73 Qz173 Qz63.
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
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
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
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Import Qz2374 Qz1c1d Qz1c1e Qz1c22.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz2375.

(* Check the allocation and the only use that writes the new buffer together. *)
Definition fills_output (k:mlstring) (size:word 64) f (args:list(exp 64)):bool:=
match args with
|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.

Definition output_pair k size f args tail:prog 64:=
DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).

Definition pair_boundary second f :=
(launch_bnd f &&negb(member_name setup_writers f)) ||create_rd f ||
(bool_decide(f=strlit "extend_memory") ||(negb second &&bool_decide(f=strlit "get_account"))).

Fixpoint pair_store second (fuel:nat) (q:prog 64):bool:=
launch_store q ||
match fuel,q with
|S n,DecCall k One g [panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>
bool_decide(g=strlit "alloc") &&fills_output k size f args &&
checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)tail
|_,_=>false end.

Lemma pairs_checked second:
checked_extra_effects(pair_store second 2)(effect_function(pair_boundary second)5)(creation_prefix second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.

Lemma pair_store_inv second n q:
pair_store second n q=true ->launch_store q=false ->
exists fuel k size f args tail,n=S fuel /\q=output_pair k size f args tail /\
fills_output k size f args=true /\
checked_extra_effects(pair_store second fuel)(effect_function(pair_boundary second)5)tail=true.
Proof.
destruct n as[|n];cbn[pair_store];intros H Off;rewrite Off in H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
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
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Import Qz2374 Qz1c1d Qz1c1e Qz1c22.
Import Qz2375 Qz2388 Qze3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Import Qz19d2 Qz1197.

Definition ca_mark:=mark_bind "ca" "alloc".
Definition creation_cut (early second:bool):=
if early then before_mark ca_mark(creation_prefix second) else creation_prefix second.

Lemma cut_pairs_checked early second:
checked_extra_effects(pair_store second 2)(effect_function(pair_boundary second)5)(creation_cut early second)=true.
Proof. destruct early;[destruct second;vm_compute;reflexivity|apply pairs_checked]. Qed.

Lemma cut_discard_origin {F} early second (h en:state 64 F) f args:
reached(creation_cut early second)h(panLang.Call(Some(None,None))f args)en ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en.
Proof.
destruct early;[|auto];unfold creation_cut.
remember(panLang.Call(Some(None,None))f args)as q eqn:E.
intro R.
assert(Images:exists site,reached(creation_prefix second)h site en /\cut_image ca_mark site q).
{ clear E;induction R as[|a v b t At (site & Path & Rel) Step].
- exists(creation_prefix second);split;[constructor|right;reflexivity].
- destruct(cut_child _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
subst q;destruct Images as(site & A & [Eq|Eq]);[now rewrite <-Eq|].
destruct site;cbn[before_mark]in Eq;
try match type of Eq with context[if ?test then _ else _]=>destruct test in Eq end;
try discriminate;rewrite Eq;exact A.
Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).



Definition pair_rule (root:prog 64)(h:state 64 F)(R:state 64 F->Prop):Prop:=
forall k size f args tail,fills_output k size f args=true ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->R x ->R z) ->
preserves_phrase root h R tail ->preserves_phrase root h R(output_pair k size f args tail).

Lemma checked_pair_watch (h:state 64 F) early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false /\f=strlit "get_account") ->calls_here site f args ->
preserves_invocation(creation_cut early second)h Inv site f args) ->
pair_rule(creation_cut early second)h Inv ->
preserves_phrase(creation_cut early second)h Inv(creation_cut early second).
Proof.
intros M Writers Pair.
enough(Scan:forall n q,checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)q=true ->
preserves_phrase(creation_cut early second)h Inv q)by exact(Scan _ _ (cut_pairs_checked early second)).
intros n;induction n as[|n IH].
all:intros q Check e r y At Ie Run Flow.
all:refine(checked_record_boundary o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ _
(fun f=>negb second &&bool_decide(f=strlit "get_account")) _ r Check _ (path_mapped _ _ _ _ M At) _ _ Ie Run Flow).
all:try solve[
intros f B;unfold pair_boundary in B;rewrite !orb_true_iff in B;
destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold create_rd in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity
|apply bool_decide_spec in Ex;subst f;left;reflexivity
|now right;right]].
all:try solve[
intros site f args B W Here x p ls rt v z Visit;
refine(Writers site f args _ Here x p ls rt v z(reached_trans _ _ _ _ _ _ At Visit));
unfold pair_boundary in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;
apply orb_true_iff in B as[R|R];
[unfold create_rd in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W
|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(pair_store_inv _ _ _ Sp Off)as(fuel & k & size & f & args & tail & Bad & _);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(pair_store_inv _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
injection E as <-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z(reached_trans _ _ _ _ _ _ At Visit)).
Qed.
End Prefix.
End Qz2389.

Module Qz238a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2382 Qzd7f Qz1c1f Qzfc Qze0 Qz18 Qz2c Qz81 Qz54 Qz491 Qz5 Qzfc2 Qz1b4c.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition size_test:=match gc_body with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition size_guard:=If size_test (Raise(strlit "EvmErr")(panLang.Const(n2w 4))) panLang.Skip.
Definition until_sender:=match before_mark account_mark gc_body with Seq _ b=>b|_=>panLang.Skip end.
Definition sender_site:=match prefix_target account_mark [] gc_body with Some q=>q|_=>panLang.Skip end.
Lemma sender_cut:prefix_target account_mark [] gc_body=Some sender_site /\
before_mark account_mark gc_body=Seq size_guard until_sender.
Proof. split;reflexivity. Qed.

Lemma size_error (s t:S) ex:
code s=guest_table ->
evaluate(before_mark account_mark gc_body,s)=(Some(Exception(strlit "EvmErr")ex),t) ->
state_frame t=state_frame s.
Proof.
intros C Run;rewrite(proj2 sender_cut),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(size_guard,s))as[[o|] u]eqn:Guard.
2:{ pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
exact(False_rect _(evm_error_free_sound _ (@evm_safe_callee_sound HostMemory.HostMemory 8)
until_sender ltac:(vm_compute;reflexivity)s t ex C Run)). }
injection Run as -> ->.
unfold size_guard in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s size_test)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;try discriminate Guard.
destruct(FLOOKUP _ _)in Guard;try discriminate Guard.
cbn[eval]in Guard;destruct(andb _ _)in Guard;try discriminate Guard;injection Guard as <- <-;reflexivity.
Qed.

Definition sender_run (en mid:S) r:Prop:=
exists x last,caller_path account_mark sender_site x gc_body en /\
reached gc_body en sender_site x /\evaluate(sender_site,x)=(r,last) /\state_frame mid=state_frame last.

Lemma find_sender (en mid:S) r:
mapped en ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_body,en)=(r,mid) ->
(state_frame mid=state_frame en /\exists ex,r=Some(Exception(strlit "EvmErr")ex)) \/sender_run en mid r.
Proof.
intros M Shape Run.
enough((exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark account_mark gc_body,en)=(r,mid)) \/
exists x last,caller_path account_mark sender_site x gc_body en /\
reached gc_body en sender_site x /\evaluate(sender_site,x)=(r,last))
as[(ex & -> & Early)|(x & last & Path & Site & Bind)].
- left;split;[exact(size_error _ _ _ (proj1 M) Early)|now exists ex].
- right;exists x,last;destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit).
rewrite Run in Back;injection Back as <-;auto.
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(checked_prefix_path _ _ _ _ (proj1 sender_cut) _ _ _ _ _(reached_root _ en)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(throwing_prefix_path _ _ _ (proj1 sender_cut) _ _ _ _ _ _(reached_root _ en)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End Qz238a.

Module Qz238b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Definition create_success_tail:=match successful_create_result with Seq _ q=>q|_=>panLang.Skip end.
Example create_success_structure:successful_create_result=Seq incorporate_success_call create_success_tail.
Proof. reflexivity. Qed.
End Qz238b.

Module Qz238c.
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
Import extra.
Import Qz3 Qz712 Qz1 Qz2017 Qz131b Qz8b1 Qz7 Qz18 Qz54 Qz491 Qz5 Qz238b Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition push_address:=discard "stack_push"[Var Local(strlit "av")].
Definition address_tail:=DecCall (strlit "av") (Comb [One;One;One;One]) (strlit "address_to_u256")
[Var Local(strlit "contract_address")] push_address.
Lemma address_tail_run {F}(s t:state 64 F)r:
code s=guest_table ->evaluate(address_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
exists x z,memory x=memory s /\globals x=globals s /\memaddrs x=memaddrs s /\be x=be s /\code x=code s /\evaluate(push_address,x)=(r,z) /\state_frame t=state_frame z.
Proof.
intros C E Flow;unfold address_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try solve[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;try solve[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct Flow as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|].
1-4,7-8:injection E as <- <-;destruct Flow as[Bad|[w Bad]];discriminate.
- destruct(_ && _)%bool in E;[|injection E as <- <-;destruct Flow as[Bad|[w Bad]];discriminate].
destruct(evaluate(push_address,_))as[o z]eqn:Z in E;injection E as <- <-.
destruct(address_call_data s u [Var Local(strlit "contract_address")] b ls rt v C ltac:(exists vs;auto) B)as(M & G).
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & By & _).
eexists;exists z;refine(conj _(conj _(conj _(conj _(conj _(conj Z eq_refl)))))).
all:first[exact M|exact G|exact D|exact By|exact(evaluate_code_invariant _ _ _ _ B)].
- injection E as <- <-;destruct Flow as[Bad|(w & Eq)];[discriminate|injection Eq as -> ->].
rewrite C in L;exfalso.
exact(evm_safe_callee_sound 6 (strlit "address_to_u256") ltac:(vm_compute;reflexivity) vs b ls rt L (set_locals ls(dec_clock s)) u w C B).
Qed.

Lemma creation_clear_data {F}(s t:state 64 F) ev empty:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(creation_set_retdata,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros C Ev Empty Run;rewrite creation_set_retdata_shape in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & out & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "empty"))as[ptr|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty out)end;try assumption.
unfold has_word;cbn[set_locals locals];vm_compute;reflexivity.
Qed.

Lemma creation_tail_run {F}(s t:state 64 F) r ev empty:
code s=guest_table ->active_child s ev ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(create_success_tail,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
mapped s ->exists x z,mapped x /\globals x=globals s /\memaddrs x=memaddrs s /\be x=be s /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory s a) /\
evaluate(push_address,x)=(r,z) /\state_frame t=state_frame z.
Proof.
intros C Ev Emp Run Flow.
change(evaluate(Seq creation_set_retdata address_tail,s)=(r,t))in Run.
destruct(cleanup_step_then creation_set_retdata address_tail s t r
ltac:(apply(evm_error_free_sound _ (@evm_safe_callee_sound F 16));vm_compute;reflexivity) C Run Flow)as(y & Clear & Tail).
destruct(creation_clear_data s y ev empty C Ev Emp Clear)as(G & W).
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _).
destruct(address_tail_run y t r (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) Tail Flow)as(x & z & Mem & Gl & Dx & Bx & Cx & Push & End).
intros M;exists x,z.
assert(Mx:mapped x)by(split;[rewrite Cx;exact(proj1(mapped_preserved _ _ _ _ Clear M))|rewrite Dx;exact(proj2(mapped_preserved _ _ _ _ Clear M))]).
refine(conj Mx(conj _(conj _(conj _(conj _(conj Push End)))))).
- exact(eq_trans Gl G).
- exact(eq_trans Dx D).
- exact(eq_trans Bx B).
- intros a I;rewrite Mem;exact(W a I).
Qed.
End Qz238c.

Module Qz238d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz238a Qz2382 Qz238c Qz1f3c Qz21c2 Qzd4 Qz1b3c Qz1 Qz1c1f Qz2017 Qz1b57 Qz4a Qz2c2 Qzde Qz8c Qz8b1 Qz1ebf Qz1852 Qze0 Qz2c Qz5 Qzfc2 Qzd3 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Import lemmas.

Definition call_data_exp:exp 64:=match gc_body with Seq _ (Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition sender_read:=Dec(strlit "msg")One(frame_slot 112)
(Dec(strlit "sender_address")One from_target sender_site).
Lemma sender_shape:gc_body=Seq size_guard
(Dec(strlit "call_data")One call_data_exp
(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq creation_set_retdata sender_read))).
Proof. reflexivity. Qed.

Definition clear_step (en x:S) ev:Prop:=
globals x=globals en /\memaddrs x=memaddrs en /\be x=be en /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory en a).

Lemma sender_path (en x:S) ev bs msg:
code en=guest_table ->frame_record ev ->active_child en ev ->empty_word en ->
target_location en ev msg bs ->w2n msg+176<=scratchStart ->
caller_path account_mark sender_site x gc_body en ->
clear_step en x ev /\exists addr,has_word x(strlit "sender_address")addr /\separated_block_account_key bs addr.
Proof.
intros C Fr Ev (w & Empty) (pm & addr & Ptr & Field & Key & Loc) Bound Path.
rewrite sender_shape in Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qz1b57.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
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
intros i I Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
assert(A:gas_cell y pm 32=panSem.Word addr).
{ unfold gas_cell;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal (@w2n 64))in Eq.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite (frame_slot_offset ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qz1852.loaded_word y _ _ pm m (gas_address_eval y _ _ 112 Ey) P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in *.
assert(M:has_word z(strlit "msg")pm)by(unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1852.loaded_word z _ _ addr v (increment_eval z _ _ (n2w 32) M) A ReadAddr)as ->.
exists addr;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Key].
Qed.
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
Import Qz223b Qz235a Qz2384 Qz21c2 Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2351 Qz2360 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz2070 Qz63 Qz68.
Import Qz479 Qz4a Qz473.
Import Qz2375 Qz1c1d.
Import Qz2389.
Import Qz1aff Qz3c9 Qz21bf.
Import Qz6f5 Qz238d Qz222a Qz1b44 Qze67 Qzf64 Qz1cfe Qz4f Qzd7b.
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
apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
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
+ intros i I Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[refund_frame_fields List.In]in I;lia.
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
End Qz238e.

Module Qz238f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2382 Qze0 Qzfc Qz238a Qz238d Qz21c2 Qz3 Qz1 Qz1c1f Qz1c20 Qz2c2 Qzde Qz8b1 Qz1ebf Qz18 Qze89 Qz2c Qz2ac Qz81 Qz54 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Definition after_sender:=match sender_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition sender_args:=[Var Local(strlit "sender_address"):exp 64].
Lemma sender_binding:sender_site=DecCall(strlit "sender")One(strlit "get_account")sender_args after_sender.
Proof. reflexivity. Qed.

Definition sender_getter (en mid:S) ev bs r:Prop:=
exists x ls rt z val last addr,
caller_path account_mark sender_site x gc_body en /\reached gc_body en sender_site x /\clear_step en x ev /\
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt /\
reached gc_body en(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\
has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\separated_block_account_key bs addr /\
evaluate(function_body guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
reached gc_body en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
state_frame mid=state_frame last.

Lemma sender_getter_run (en mid:S) ev msg bs r:
mapped en ->frame_record ev ->active_child en ev ->empty_word en ->
target_location en ev msg bs ->w2n msg+176<=scratchStart ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
sender_run en mid r ->sender_getter en mid ev bs r.
Proof.
intros M Fr Ev Emp Target Bound Flow (x & y & Path & Site & Bind & Exit).
destruct(sender_path en x ev bs msg(proj1 M)Fr Ev Emp Target Bound Path)as(Clear & addr & A & Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,Qz81.entry_call x(strlit "get_account")sender_args b ls rt /\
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
- destruct(Qz1c20.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1c20.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz238f.

Module Qz2390.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qz159 Qzf01 Qzf21 Qz1386 Qzef6 Qzf0c Qze97 Qzf86 Qz54a Qz6f5 Qzc08 Qz4a Qz8b1 Qzd4 Qze96.
Open Scope N_scope.


Import Qzebc Qz4f Qz238d Qzde Qze67 Qz68 Qzc06.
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
apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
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
Import Qz2377 Qz21bf Qz2378 Qz237e Qz2244 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2351 Qz2381 Qz2240 Qz2238 Qz1f39 Qz8b7 Qz1b56 Qz3 Qz1 Qz1197 Qz44f Qz4a Qzde Qzfc Qz8b1 Qz480 Qz23 Qz1ebf Qzd52 Qz12bc Qz1aff Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1e Qz173 Qz63 Qz4f.
Import Qzd4 Qz1c5b Qz8b8 Qz21bc.
Import Qz2383 Qz2375 Qz1c1d.
Import Qz238e Qz238d Qz238f Qz235a Qz188a Qz68 Qz1c1f Qz2374.
Import Qz2390 Qz1efd Qz1cf9 Qz1c5a Qzf86 Qz6f5 Qzf21 Qz159.
Import Qz1828 Qz1c4d Qze67.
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
reached Qz1e.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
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
apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
Qed.
End Loss.
End Qz2391.

Module Qz2392.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2386 Qz2385 Qz2243 Qz2362 Qz235c Qz235f Qz2238 Qz8b7 Qz1b56 Qz3 Qz3c9 Qz44f Qzde Qz12fd Qzfc Qz480 Qz1aff Qzf45 Qz18 Qzdf7 Qz12fe Qz5d5 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz5 Qz1e Qzf73 Qz63.
Import Qz2240.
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
Qz81.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.

Theorem paid_accounts_only input ctxt s0 k sys h op ev lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2392.

Module Qz2393.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2386 Qz2385 Qz2243 Qz2362 Qz235c Qz235f Qz2238 Qz8b7 Qz1b56 Qz3 Qz3c9 Qz44f Qzde Qz12fd Qzfc Qz480 Qz1aff Qzf45 Qz18 Qzdf7 Qz12fe Qz5d5 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz5 Qz1e Qzf73 Qz63.
Import Qze3 Qz2ac Qz1 Qz2244 Qz1f39 Qz1ebf Qz1197 Qz23 Qzd52 Qz173 Qz2392.
Import Qz2240.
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
Qz81.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->~exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\
separated_block_account_key bs addr) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.


Theorem reduce_paid_getter input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2393.

Module Qz2394.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2386 Qz2385 Qz2243 Qz2362 Qz235c Qz235f Qz2238 Qz8b7 Qz1b56 Qz3 Qz3c9 Qz44f Qzde Qz12fd Qzfc Qz480 Qz1aff Qzf45 Qz18 Qzdf7 Qz12fe Qz5d5 Qz1c63 Qz31e Qz81 Qz55 Qz5 Qz1e Qzf73 Qz63.
Import Qze3 Qz2ac Qz1 Qz2244 Qz1f39 Qz1ebf Qz1197 Qz23 Qzd52 Qz173 Qz2392.
Import Qz2240.
Import Qz2393 Qz2381 Qz21c2 Qz1f3c Qz8b1 Qz21bb Qz54.
Import Qz2377.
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
Qz81.entry_call x(strlit "is_account_alive")args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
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
End Qz2394.

Module Qz2395.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz2386 Qz2385 Qz2243 Qz2362 Qz235c Qz235f Qz2238 Qz8b7 Qz1b56 Qz3 Qz3c9 Qz44f Qzde Qz12fd Qzfc Qz480 Qz1aff Qzf45 Qz18 Qzdf7 Qz12fe Qz5d5 Qz1c63 Qz31e Qz81 Qz54 Qz55 Qz5 Qz1e Qzf73 Qz63.
Import Qze3 Qz2ac Qz1 Qz2244 Qz1f39 Qz1ebf Qz1197 Qz23 Qzd52 Qz173 Qz2392.
Import Qz2240.
Import Qz2394 Qz237e Qz4f Qz4a.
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
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2395.

Module Qz2396.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qzfb5 Qzfad Qz4f5.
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
End Qz2396.

Module Qz2397.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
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
End Qz2397.

Module Qz2398.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_base_expr : exp 64:=Op Add [Const(n2w 375);Panop Mul [Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qz7 Qzf1 Qzd0 Qzfab Qzf9e Qz55 Qz2397 Qz8b1.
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
End Qz2398.

Module Qz2399.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition log_base_expr : exp 64:=Op Add [Const(n2w 375);Panop Mul [Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qz7 Qzf1 Qzd0 Qzfab Qzf9e Qz2397 Qz8b1.
Import Qz2398 Qz176 Qzde Qz2dd Qze0a Qz55 Qzdb.
Lemma paid_access_memory {F}(s t:state 64 F) ev gas fee delta tail rv:
code s=guest_table ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(access_region tail,s)=(Some(panSem.Return rv),t) ->
fee<>gas_ceiling_word /\w2n fee+100<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init & last & [= <-] & Run & ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in *.
destruct(seq_return_after _ _ _ _ _ (Qzdf.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros e H;discriminate H) switch_access eq_refl) Run)as(after & Step & Next).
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
End Qz2399.

Module Qz239a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.

Import Qzfb7 Qzfb6 Qzfb2 Qzfad Qzfb5.
Import Qzfb9 Qzfb8.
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
End Qz239a.

Module Qz239b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
Import Qzfba Qzfb8 Qzfb6 Qz239a.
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

Import Qz2397.
End Qz239b.

Module Qz239c.
Import Qz54.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
Import Qz2397 Qz2399 Qz176 Qz120 Qz12ef Qz871 Qze0a Qzd7b Qz480 Qzf73 Qze0 Qz2c Qz1d2 Qz175 Qz81.
Import Qz239b.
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
(Qzfb6.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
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
assert(Capped:(Qzfb6.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(paid_joint_memory entry z ev cur f delta (w2n gas) M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(joint_output_fits entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End Qz239c.

Module Qz239d.
Import Qz54.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz701 Qz702 Qz185 Qz3 Qz5 Qz18 Qzde Qzd4 Qz6ff Qz190 Qz700 Qz480 Qz17d Qz9d Qz50 Qz4d Qz8c Qz67 Qz175 Qzd3 Qz3b9 Qz86d Qz173 Qz3d2 Qz2ec Qz149 Qz1a8 Qz68 Qz1 Qz81 Qz6f5 Qz71b Qz86b.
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
apply (Other (ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !Qz4a.frame_slot_offset in Eq by lia;lia.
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
End Qz239d.

Module Qz239e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Local Opaque evaluate.
Import Qzf9c Qz2dd Qzd7b Qz17c Qz3e4 Qz1c6 Qze93 Qz8b1 Qz415 Qz8f Qz131c.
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
End Qz239e.

Module Qz239f.
Import Qz54.
Import Qzd7f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
Import Qz2397 Qz2399 Qz176 Qz120 Qz12ef Qz871 Qze0a Qz480 Qzf73 Qze0 Qz2c Qz1d2.
Import Qz239c Qz1333 Qz2e9 Qzfc Qz81 Qz496 Qz2b5 Qz2c8 Qz17b ProtectedGlobal Qz61c Qz86f Qze3 Qz2ac Qz3e4 Qz17c Qzd7b Qz68.
Import Qz239d Qz702 Qz872.
Import Qz239e Qzfa1 Qz2c5 Qzf60 Qzf98 Qza1 Qze75 Qzf7.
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
assert(Enter:Qz81.entry_call caller(strlit "extend_memory")[quote_arg] p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[quote_arg]=Some vs)in Args;unfold quote_arg,quote_key in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Cc:code caller=guest_table)by(now rewrite(reached_code _ _ _ _ At)).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|exists finish;split;[exact Prefix|exact Data]]]]]].
Qed.
End Qz239f.

Module Qz23a0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Import Qz2374 Qz1197 Qz239f.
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
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1c19.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite <-(W i I);unfold gas_cell;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;congruence.
Qed.
End Prefix.
End Qz23a0.

Module Qz23a1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz4f5 Qz1a8 Qz21be Qz21bf Qz1cfe Qz21c1 Qz2226 Qz1b1d Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz50 Qz2c8 Qzfc Qz8b1 Qz127b Qz1aff Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz239f Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz1cc Qz5 Qz4b5 Qz173 Qz63 Qz68.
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
intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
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
End Qz23a1.

Module Qz23a2.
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
Import Qza1 Qzee Qzd4 Qz3 Qz1 Qzed Qz8c Qz8b1 Qz2dd Qzd0 Qzdf Qzf1 Qz67 Qzfab Qzf9e Qz55 Qz5 Qz4d Qz176 Qz8f.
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
destruct(seq_return_after _ _ _ _ _ (Qzdf.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros e H;discriminate H) switch_transfer eq_refl) Run)as(after & Step & Next).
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
destruct(seq_return_after _ _ _ _ _ (Qzdf.all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros e H;discriminate H) switch_access eq_refl) Run)as(after & Step & Next).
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
End Qz23a2.

Module Qz23a3.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.
Import words.
Import Qz239f Qzfc Qz2e9 Qz2070 Qz2c8 Qze3 Qzf7 Qz480 Qz1cc Qz2c Qz55.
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
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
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
End Qz23a3.

Module Qz23a4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz23a2 Qz23a3 Qz2e9 Qza1 Qzd7f Qze75 Qz3 Qz1 Qzf98 Qzfc Qz480 Qzfa1 Qz7 Qze0 Qz239f Qzfb3 Qz81 Qz54 Qz55 Qzf7 Qz5 Qz176.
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
assert(Enter:Qz81.entry_call caller(strlit "extend_memory")[quote_arg] p ls rt)by(exists vs;auto).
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
End Qz23a4.

Module Qz23a5.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qz4f5 Qz223b Qz23a1 Qz2240 Qz23a4 Qz2e9 Qz15ea Qz1b56 Qzd4 Qz3 Qzde Qz8c Qzfc Qz8b1 Qz480 Qze0 Qz31e Qz81 Qzf7 Qze3 Qz5.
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
exists b ls rt v z,Qz81.entry_call x(strlit "get_account")args b ls rt /\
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
Qz81.entry_call x(strlit "get_account")args b ls rt ->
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
End Qz23a5.

Module Qz23a6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzfc Qz1b56 Qz239f.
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
End Qz23a6.

Module Qz23a7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Import Qz23a1 Qz2374 Qz1197 Qz68 Qz239f.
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
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1c19.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep.
rewrite <-W;unfold gas_cell;apply Keep;intros j J Eq.
apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
* apply bool_decide_spec in Z;subst f.
exact(reader_invocation _ e Inv (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) T0 M site args Here x p ls rt r0 z R Full En Body Flow).
Qed.
End Prefix.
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
Import Qz21bf Qz223b Qz235a Qz2384 Qz21c2 Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2351 Qz2360 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz2070 Qz63 Qz68.
Import Qz23a0 Qz23a5 Qz2240 Qz1623 Qz2e9 Qze50 Qz479 Qz872.
Import Qz23a6 Qz473 Qz4a Qz23a1 Qz23a7 Qz239f.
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
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark funds_mark(function_body f0))h site x ->
Live ev rec a x ->Qz81.entry_call x f args p ls rt ->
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
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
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
End Qz23a8.

Module Qz23a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz4f5 Qz101e Qz1cd Qzd4 Qz3 Qz1 Qz1b58 Qzf6a Qz1c1b Qz1bec Qz40 Qz1011 Qz81 Qz54 Qz55 Qz5 Qz101f.
Import Qz1f3c Qzfb4 Qzdb Qzea Qz236c.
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
End Qz23a9.

Module Qz23aa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz23a2 Qzea Qzd4 Qz3 Qz12ef Qze0a Qzde Qz8b1 Qz120 Qz2397 Qze0 Qz18 Qz871 Qzdb Qz67 Qz239b Qzfb6 Qzfb3 Qzfa0 Qz81 Qz54 Qz55 Qzfb4 Qz5 Qz175.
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
(Qzfb6.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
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
assert(Capped:(Qzfb6.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(paid_joint_memory entry z ev cur f delta (w2n gas) M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(joint_output_fits entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End Qz23aa.

Module Qz23ab.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz23a2 Qz23aa Qzee Qzea Qzd4 Qz3 Qzde Qz8b1 Qz480 Qzdf Qze0 Qz18 Qz872 Qz67 Qz16d Qz2ac Qzfb6 Qzfb3 Qz81 Qz54 Qz55 Qzf7 Qze3 Qzfb4 Qz5 Qz702 Qz239d Qz4d Qz176 Qzd3 Qzf73 Qz175 Qz8f.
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
destruct(Qz16d.read_one_scalar _ _ _ Read)as([w] & ->).
exists (set_var(strlit "to")(ValWord w)s),z.
exact(conj(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Read eq_refl))(conj Body(conj eq_refl eq_refl))).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Body & Tail & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid At Run Args L Body)as Guard.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@read_only_sound F (fun _=>false)
ltac:(intros f Bad;discriminate Bad)(function_body guestFn_u256_is_zero)eq_refl st mid _ C Body)as D end.
destruct(seq_return_after _ _ _ _ _ (Qzdf.all_returns_sound (fun _=>false)(fun _=>False)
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
(Qzfb6.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(scanned_pricing_frame 8 prog prog s s t ev rv _ 7 (paid_quote_scan op Op) M Fr Ev (reached_root _ s) Run)as(v & e & Reach & Body & Eouter & Globals & Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg & z & Read & Exec & DeclEnd).
destruct(Qz16d.read_one_scalar _ _ _ Read)as([w] & ->).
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
End Qz23ab.

Module Qz23ac.
Import Qz54.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
Import Qz2397 Qz2399 Qz176 Qz120 Qz12ef Qz871 Qze0a Qz480 Qzf73 Qze0 Qz2c Qz1d2.
Import Qz239c Qz1333 Qz2e9 Qzfc Qz81 Qz496 Qz2b5 Qz2c8 Qz17b ProtectedGlobal Qz61c Qz86f Qze3 Qz2ac Qz3e4 Qz17c Qzd7b Qz68.
Import Qz239d Qz702 Qz872.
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
(Qzfb6.memory_price_words(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(scanned_pricing_frame 8 prog prog s s t ev rv (pricing_after_operands op) 6 (scanned_to_quote op Op) M Fr Ev (reached_root _ s) Run)as(v & e & Reach & Body & Eouter & Globals & Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg & z & Read & Exec & DeclEnd).
destruct(Qz16d.read_one_scalar _ _ _ Read)as([w] & ->).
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
End Qz23ac.

Module Qz23ad.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
Import Qz2397 Qz2399 Qz176 Qz120 Qz12ef Qz871 Qze0a Qz480 Qzf73 Qze0 Qz2c Qz1d2.
Import Qz239c Qz1333 Qz2e9 Qzfc Qz81 Qz496 Qz2b5 Qz2c8 Qz17b ProtectedGlobal Qz61c Qz86f Qze3 Qz2ac Qz3e4 Qz17c Qzd7b Qz68.
Import Qz239d Qz702 Qz872.
Import Qz23ac Qz239e Qzfa1 Qz2c5 Qzf60 Qzf98 Qza1 Qze75 Qzf7.
Import Qz239f Qzf6a Qzf59 Qz1cc.
Import Qzf6e Qz4f5 Qz18e Qz50 Qze1 Qz67 Qz478 Qz56 Qz31e Qz173.
Definition price_prefix op:=before_mark paid_expand_mark(paid_access_code op).
Definition price_leaf(p:prog 64):=arithmetic_read_only(fun _=>false)p ||
match p with Store a e=>slot_write [184] a e|_=>false end.










Definition length_at {F}(s:state 64 F)ev cur:=active_child s ev /\gas_cell s ev 32=panSem.Word cur.
Lemma length_at_data {F}(s t:state 64 F)ev cur:memory_globals t=memory_globals s ->length_at s ev cur ->length_at t ev cur.
Proof. unfold length_at,active_child,gas_cell;intros E;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);auto. Qed.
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
Import BBCopy Qz23ab Qz23a4 Qzea Qzd4 Qz3 Qz17c Qzf98 Qz3e4 Qzde Qzfc Qz8b1 Qz480 Qz127b Qz18 Qz2ac Qz239f Qz23ad Qz81 Qz54 Qz6f5 Qz239e Qzf7 Qze3 Qzfb4 Qz5 Qz63.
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
End Qz23ae.

Module Qz23af.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.
Import words.
Import Qz239f Qzfc Qz2e9 Qz2070 Qz2c8 Qze3 Qzf7 Qz480 Qz1cc Qz2c Qz55.
Local Opaque evaluate guest_table guestAst.
Import Qz23a3 Qz23a4 Qz23a9 Qz1b56 Qz142c Qzea Qz8b1 Qzfb4 Qz54.
Import Qz23ae Qz18 Qzde Qz127b Qz63 BBCopy Qzd4.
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
End Qz23af.

Module Qz23b0.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Import Qz20b4 Qz21bf Qz21bb Qz21c2 Qz21bc Qz2351 Qz182f Qz222b Qz1c09 Qz1c13 Qz1f3a Qz8b7 Qzde Qz473 Qz8b1 Qz44f Qz159 Qz1c23 Qz188a Qz1889 Qz1aff Qz1895 Qz127b Qz63 Qz1c74 Qz1323 Qz1322 Qz6a5 Qz8c5 Qz129f Qz129d Qzd60 Qzc0c Qzf45 Qz235a Qz4f Qze93 Qz4a Qz6f5.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Record fresh_output {F}(x z:state 64 F)(hp stop:word 64):Prop:={
fresh_old : heap_ptr_at x hp;
fresh_new : heap_ptr_at z stop;
fresh_aligned : aligned 3 stop;
fresh_span : w2n hp<=w2n stop<=w2n heap_limit;
fresh_globals : forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;
fresh_domain : memaddrs z=memaddrs x;
fresh_byte : be z=be x;
fresh_low : forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;
fresh_high : forall a,scratchStart<=w2n a ->memory z a=memory x a
}.

Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma fresh_slots i:i<=232 ->gas_cell z ev i=gas_cell x ev i.
Proof.
intros Bound;unfold gas_cell;apply(fresh_high _ _ _ _ Out).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma fresh_stack (s:state 64 F):
forall a,w2n rec<=w2n a ->
cellP x ev rec a(memory s a) ->placed_frame_buffer x ev ->guest_arenas x ->
cellP z ev rec a(memory s a) /\placed_frame_buffer z ev /\guest_arenas z /\record_words x z rec.
Proof.
intros a LevelA (Stack & Bank & Cell) Buffer (h & fp & sp & (H & Fp & Sp) & L & _ & A & B & C & _ & Al & Als).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)H)as Eq;subst h.
pose proof(fresh_globals _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V & R & _) & _ & e & r & E & T & _ & Low & _).
unfold active_child in V,E;rewrite R in T;now injection T as <-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)
by(intros;apply(fresh_high _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;intro Bad;subst k;destruct I as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];discriminate Eq. }
split.
- split;[exact(executing_stack_high_keys x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !fresh_slots by lia;exact(Bank b cap)|].
rewrite <-Cell;exact(High a LevelA).
- split.
+ unfold placed_frame_buffer,load_table in Buffer|-*;pose proof fresh_slots as Slots;unfold gas_cell in Slots;rewrite !Slots by lia.
rewrite G by discriminate;exact Buffer.
+ split.
* exists stop,fp,sp;split.
-- unfold arena_pointers;rewrite (G (strlit "frame_mem_ptr")ltac:(discriminate)),(G (strlit "scratch_ptr")ltac:(discriminate)).
exact(conj(fresh_new _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(fresh_span _ _ _ _ Out)as Span;change(w2n heap_limit)with scratchStart in Span.
exact(conj (N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ Out)(conj Al Als))))))).
* intros i I;unfold gas_cell;apply High;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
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
Import Ast HostMemory.
Import Qzf64 Qze6b Qz4f5 Qz1a8 Qz21be Qz21bf Qz2227 Qz1cfe Qz2351 Qz21e6 Qz2241 Qz2240 Qz21c1 Qz2226 Qz1b56 Qz1ac0 Qzd4 Qz3 Qzfcc Qz3c9 Qzd7b Qz4a Qzde Qz2c8 Qzfc Qz127b Qz1aff Qz1c19 Qz1bec Qz477 Qz1b51 Qz1bee Qz1b27 Qz18 Qz872 Qze89 Qze6a Qz2ac Qz498 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz491 Qz5 Qz173 Qz63.
Import Qz2374 Qz1c1d Qz1c1e Qz1c22.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz2375.


Import Qz2388 Qz2389 Qz4f Qze3 Qze50 Qz159 Qz1.

Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).

Definition output_step:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached root h(panLang.Call(Some(None,None))f args)en ->
R x ->heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
(w2n hp<=w2n heap_limit ->w2n hp+w2n size<=w2n(heap_next hp size)) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->has_word en k hp ->
Qz81.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.

Lemma output_quiet k size f args:fills_output k size f args=true ->evm_quiet_fn f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;
apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.

Lemma pair_from_output:mapped h ->output_step ->pair_rule root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call x(strlit "alloc")[panLang.Const size] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
2:{ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(evm_free_sound(b,set_locals ls(dec_clock x))(proj1 Mx)
(quiet_callee x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity)) _ _ B ex eq_refl). }
destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(Sh & Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in *.
set(call:=panLang.Call(Some(None,None))f args)in *.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as <- <-.
match goal with |-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _) end.
injection A as <-.
assert(Fd:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u size v(proj1 Mx)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G) end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None /\R mid).
{ assert(Good:launch_flow out)by(destruct out;[injection Run as <- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as <- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as <- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:Qz81.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as <- <-;contradiction].
- destruct(negb _)in Write;[injection Write as <- <-;contradiction|].
injection Write as <- <-;split;[reflexivity|].
match goal with |-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _) end.
refine(Step k size f args x hp en p l sh val z Fill AtC Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(evm_free_sound(p,set_locals l(dec_clock en))(proj1 Men)
(quiet_callee en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill)) _ _ Body ex eq_refl). }
destruct Post as(-> & I).
exact(Tail mid _ last (reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write)) I Run Flow).
Qed.
End Output.
End Qz23b1.

Module Qz23b2.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Import Qz20b4 Qz21bf Qz21bb Qz21c2 Qz21bc Qz2351 Qz182f Qz222b Qz1c09 Qz1c13 Qz1f3a Qz8b7 Qzde Qz473 Qz8b1 Qz44f Qz159 Qz1c23 Qz188a Qz1889 Qz1aff Qz1895 Qz127b Qz63 Qz1c74 Qz1323 Qz1322 Qz6a5 Qz8c5 Qz129f Qz129d Qzd60 Qzc0c Qzf45 Qz235a Qz4f Qze93 Qz4a Qz6f5.
Import alist.
Import extra.
Import Qz23b0 Qz2388 Qz23b1 Qz3 Qz1387 Qz1018 Qz1017 Qz17d Qz9d Qz81 Qz1 Qz18.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Definition writer_cells {F}(en z:state 64 F)(hp:word 64):Prop:=
globals z=globals en /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory en a) /\
(forall a,scratchStart<=w2n a ->memory z a=memory en a).

Lemma writer_fresh {F}(x en z:state 64 F)hp size body ret:
heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
w2n hp+w2n size<=w2n(heap_next hp size) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->
evaluate(body,en)=(Some(panSem.Return ret),z) ->writer_cells en z hp ->
fresh_output x z hp(heap_next hp size).
Proof.
intros P Max Room Mem Gl D B Run (G & Low & High).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
constructor.
- exact P.
- unfold heap_ptr_at;rewrite G,Gl,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros k Ne;rewrite G,Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(eq_trans Dz D).
- exact(eq_trans Bz B).
- intros a A End;rewrite (Low a A End),Mem;reflexivity.
- intros a A;rewrite (High a A),Mem;reflexivity.
Qed.

Lemma salt_cells {F}(en z:state 64 F)hp ret:
code en=guest_table ->has_word en(strlit "out")hp ->w2n hp+32<=scratchStart ->
evaluate(function_body guestFn_u256_to_be32,en)=(Some(panSem.Return ret),z) ->
writer_cells en z hp.
Proof.
intros C Key Room Run.
destruct(u256_writes en z hp ret C Key ltac:(change(dimword 64)with 18446744073709551616;
change scratchStart with 2952790016 in Room;lia) Run)as(G & W).
split;[exact G|split;intros;apply W;lia].
Qed.

Definition output_callee (f:mlstring) (size:word 64)(b:prog 64):Prop:=
(size=n2w 32 /\f=strlit "u256_to_be32" /\b=function_body guestFn_u256_to_be32) \/
(size=n2w 24 /\
((f=strlit "compute_contract_address" /\b=function_body guestFn_compute_contract_address) \/
(f=strlit "compute_create2_contract_address" /\b=function_body guestFn_compute_create2_contract_address))).

Lemma writer_destination {F}(en:state 64 F) k size f args hp b ls rt:
code en=guest_table ->fills_output k size f args=true ->has_word en k hp ->
Qz81.entry_call en f args b ls rt ->
output_callee f size b /\has_word(set_locals ls(dec_clock en))(strlit "out")hp.
Proof.
intros C A Key (vs & Eval & Look & _).
assert(F1:FLOOKUP guest_table(strlit "compute_contract_address")=Some(
[(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP guest_table(strlit "compute_create2_contract_address")=Some(
[(strlit "addr",One);(strlit "salt",One);(strlit "code",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_compute_create2_contract_address,One)))by(vm_compute;reflexivity).
unfold fills_output in A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end.
all:apply andb_true_iff in A as[A Name];apply andb_true_iff in A as[Dst Size];
apply bool_decide_spec in Dst,Size,Name;subst f size;rewrite <-Dst in Eval;
cbn[extra.OPT_MMAP]in Eval;unfold has_word in Key;
change(eval en (Var Local k))with(FLOOKUP(locals en)k)in Eval;rewrite Key in Eval;
repeat match type of Eval with context[eval ?st ?q]=>destruct(eval st q);try discriminate Eval end;
cbn in Eval;try discriminate Eval;injection Eval as <-;
unfold lookup_code in Look;rewrite C in Look;first[rewrite u256_lookup in Look|rewrite F1 in Look|rewrite F2 in Look];
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;
[unfold output_callee;auto 8|unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
End Qz23b2.

Module Qz23b3.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Import Qz20b4 Qz21bf Qz21bb Qz21c2 Qz21bc Qz2351 Qz182f Qz222b Qz1c09 Qz1c13 Qz1f3a Qz8b7 Qzde Qz473 Qz8b1 Qz44f Qz159 Qz1c23 Qz188a Qz1889 Qz1aff Qz1895 Qz127b Qz63 Qz1c74 Qz1323 Qz1322 Qz6a5 Qz8c5 Qz129f Qz129d Qzd60 Qzc0c Qzf45 Qz235a Qz4f Qze93 Qz4a Qz6f5.
Import Qz23b0.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n sponge_frontier<=w2n bs).

Lemma output_log (Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->log_footprint x z ev rec hp Q.
Proof.
intros Keep.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(conj St(conj(G (strlit "bs") ltac:(discriminate))(conj(G (strlit "ts") ltac:(discriminate))(conj Keep(conj _ _))))).
- intros i I;apply(fresh_slots x z hp stop ev rec Out Fr Gap);lia.
- exists stop;exact(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))).
Qed.

Lemma fresh_layout old fresh warm:
runtime_lookup_layout x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Floor
(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.

Lemma fresh_rows address lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(log_rows_post x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After (fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _ (output_log _ _)).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(fresh_low _ _ _ _ Out);
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
End Qz23b3.

Module Qz23b4.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Import Qz20b4 Qz21bf Qz21bb Qz21c2 Qz21bc Qz2351 Qz182f Qz222b Qz1c09 Qz1c13 Qz1f3a Qz8b7 Qzde Qz473 Qz8b1 Qz44f Qz159 Qz1c23 Qz188a Qz1889 Qz1aff Qz1895 Qz127b Qz63 Qz1c74 Qz1323 Qz1322 Qz6a5 Qz8c5 Qz129f Qz129d Qzd60 Qzc0c Qzf45 Qz235a Qz4f Qze93 Qz4a Qz6f5.
Import Qz23b0 Qz23b3 Qz12fe Qzf64.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Fresh.
Context (x z:state 64 HostMemory.HostMemory)(hp stop ev rec:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(St:startup_stack z ev rec)
(Floor:w2n sponge_frontier<=w2n bs).

Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>paid_tables bs pl rows n bo arr tx log buf msg fence first y).

Lemma fresh_tables:
Tables x ->root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
Tables z /\root_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev /\
preserves_reservations x z bs tx msg fence first /\target_cells x z ev msg.
Proof.
intros (Ix & Order & Stg & Cr) (a & b & Linked).
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h & old & fresh & warm & L & _).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(fresh_layout x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(fresh_domain _ _ _ _ Out)as D;pose proof(fresh_byte _ _ _ _ Out)as B.
pose proof(fresh_globals _ _ _ _ Out)as G.
pose proof(fresh_span _ _ _ _ Out)as Span.
pose proof(fresh_new _ _ _ _ Out)as P.
assert(Foot:log_footprint x z ev rec hp (lookup_layout_cell bs tx msg ((old++fresh)++warm))).
{ eapply output_log; eassumption. }
destruct(log_read_post x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm
(conj L Ix) Linked D B Foot)as((_ & It) & Link).
pose proof L as(H & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+ apply(transaction_field_floor_frame x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ assert(Post:forall spec,List.In spec tx_rows ->linked_transaction_field x tx spec ->linked_transaction_field z tx spec).
{ intros spec I (q & row & Q & Slot & Row).
pose proof(heap_fold x hp q H Q)as E;subst q.
destruct(row_binding_member x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(cold_layout_index_field x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I (Fit spec I)(conj Dom Slot)Row(proj1 Span)D B
(fun c C=>Keep c(lookup_layout_without_warm bs tx msg old fresh warm c C)))as((_ & Slt) & R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+ exact(layout_reservations x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P
(fresh_aligned _ _ _ _ Out) Span (G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) D B Keep).
+ split.
* apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* intros c High;apply(fresh_high _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qz23b4.

Module Qz23b5.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Import Qz20b4 Qz21bf Qz21bb Qz21c2 Qz21bc Qz2351 Qz182f Qz222b Qz1c09 Qz1c13 Qz1f3a Qz8b7 Qzde Qz473 Qz8b1 Qz44f Qz159 Qz1c23 Qz188a Qz1889 Qz1aff Qz1895 Qz127b Qz63 Qz1c74 Qz1323 Qz1322 Qz6a5 Qz8c5 Qz129f Qz129d Qzd60 Qzc0c Qzf45 Qz235a Qz4f Qze93 Qz4a Qz6f5.
Import Qz23b0 Qz23b3 Qz1390 Qz21ab Qz11c8.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses (Out:fresh_output x z hp stop)(Fr:frame_record ev)(St:startup_stack z ev rec)
(Floor:w2n sponge_frontier<=w2n bs).

Lemma fresh_cache ws item kb:
w2n sponge_frontier<=w2n ws ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low ((h & H & _ & _ & Base & Ready) & Clear & Buf & q & old & fresh & warm & L & Sep).
pose proof(heap_fold x hp h(fresh_old _ _ _ _ Out)H)as E;subst h.
pose proof(heap_fold x hp q(fresh_old _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (G (strlit "ws")ltac:(discriminate)) D B _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate)) D B _).
intros a A;exact(Mem a (N.le_trans _ _ _ Floor(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.

Lemma fresh_cache_all (s start:state 64 F) ws item kb:
witness_cache_after_workspaces start ws ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall w q key,cache_prefix s w q key bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix x w q key bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix z w q key bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Work C w q key K.
destruct(live_cache_unique s ws item w q(proj1 C)(proj1 K))as(-> & ->).
exact(fresh_cache ws item key(proj1 Work)).
Qed.
End Fresh.
End Qz23b5.

Module Qz23b6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz223b Qz235a Qz2384 Qz21c2 Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2351 Qz2360 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz2070 Qz63 Qz68.
Import Qz479 Qz4a Qz473.
Import Qz2375 Qz1c1d.
Import Qz2389.
Import Qz1aff Qz3c9 Qz21bf.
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
Live ev rec watch x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->finish_or_error v ->
Live ev rec watch z /\record_words x z rec.

Lemma creation_joint (start h pre:S) early second r ev rec watch:
code start=guest_table ->
reached Qz1e.entry_call start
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
End Qz23b6.

Module Qz23b7.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Import Qz20b4 Qz21bf Qz21bb Qz21c2 Qz21bc Qz2351 Qz182f Qz222b Qz1c09 Qz1c13 Qz1f3a Qz8b7 Qzde Qz473 Qz8b1 Qz44f Qz159 Qz1c23 Qz188a Qz1889 Qz1aff Qz1895 Qz127b Qz63 Qz1c74 Qz1323 Qz1322 Qz6a5 Qz8c5 Qz129f Qz129d Qzd60 Qzc0c Qzf45 Qz235a Qz4f Qze93 Qz4a Qz6f5.
Import Qz23b0 Qz23b3 Qz23b4 Qz23b5 Qz1f39 Qz2243 Qz2360 Qz23b6 Qz2375 Qz2388 Qz23b1 Qz18 Qz81 Qz1 Qz2ac Qze3.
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
Qz81.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->
fresh_output x z hp (heap_next hp size).

Theorem buffers_from_footprints h early second:
mapped h ->output_footprints h second ->
creation_buffers s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch.
Proof.
intros M Steps;apply(pair_from_output _ h Live M).
intros k size f args x hp en b ls rt val z Fill Visit I H Max Room Mem Gl D B Key Enter Run.
refine(fresh_context x z hp (heap_next hp size) _ I).
refine(Steps k size f args x hp en b ls rt val z Fill (Qz2389.cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound.
Qed.
End Prefix.
End Qz23b7.

Module Qz23b8.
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
Import Qzd65 Qz20ae Qz20b1 Qz1f47 Qzd4 Qz156b Qz156a Qz1386 Qz184e Qz1f4a Qz18c6 Qz1376 Qzd52 Qz1ba Qz1321 Qze99 Qze97 Qz5 Qz670 Qzc08.
Import Qz20b4 Qz21bf Qz21bb Qz21c2 Qz21bc Qz2351 Qz182f Qz222b Qz1c09 Qz1c13 Qz1f3a Qz8b7 Qzde Qz473 Qz8b1 Qz44f Qz159 Qz1c23 Qz188a Qz1889 Qz1aff Qz1895 Qz127b Qz63 Qz1c74 Qz1323 Qz1322 Qz6a5 Qz8c5 Qz129f Qz129d Qzd60 Qzc0c Qzf45 Qz235a Qz4f Qze93 Qz4a Qz6f5.
Import alist.
Import extra.
Import Qz23b0 Qz2388 Qz23b1 Qz1387 Qz1018 Qz1017 Qz17d Qz9d Qz81 Qz1 Qz18.
Import Qz23b2 Qz23b7 Qz2375 Qz2389 Qz23b6 Qz3 Qz44e Qz41a Qz17c Qz2ac Qze3 Qz2243.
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
End Qz23b8.

Module Qz23b9.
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
Import Qz3 Qz17c ProtectedGlobal Qz5 Qz159.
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
assert(Ok:forallb(Qz17c.entry_ok k allow)(functions guestAst)=true).
{ apply forallb_forall;intros item I;pose proof(proj1(forallb_forall _ _)Closed item I)as H.
unfold heap_entry in H;unfold Qz17c.entry_ok;apply orb_true_iff in H;apply orb_true_iff.
destruct H as[H|H];[now left|right;now apply heap_only_sound]. }
exact(run_keeps_key k allow Ok (function_body fn,s) C
(heap_only_sound k Ne (function_body fn) ltac:(destruct Kind as[->| ->];assumption))r t Run).
Qed.
End Qz23b9.

Module Qz23ba.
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

Import Qz5c5 Qz1c6 Qz3 Qz19c4 Qz19c6 Qz19c9 Qz1 Qz150 Qz38b Qz4a Qz197 Qz378 Qz7 Qz414 Qz416 Qz41a Qz42 Qz67 Qze7 Qz393 Qz389 Qz5 Qz4d Qz38d Qz9e Qz159 Qz173 Qz392 Qz38e Qz8f Qz4f.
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
End Qz23ba.

Module Qz23bb.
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

Import Qz4f7 Qz1c6 Qz23ba Qz3 Qz19c4 Qz1 Qz150 Qz378 Qz4f6 Qz698 Qz7 Qz414 Qz416 Qz41a Qz67 Qze7 Qz5 Qz159 Qze6 Qz4f Qz77b.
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
End Qz23bb.

Module Qz23bc.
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

Import Qz1c6 Qz23ba Qz23bb Qz1 Qz4a Qz378 Qz698 Qz7 Qz414 Qz416 Qz1b26 Qz41a Qz9d Qze7 ProtectedGlobal Qz5 Qz159 Qz14f9 Qz4f Qz77b.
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
End Qz23bc.

Module Qz23bd.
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
Import Qz23b8 Qz23b9 Qz23ba Qz44f Qz414 Qz5 Qz10cb Qz4f.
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
End Qz23bd.

Module Qz23be.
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
Import Qz23b8 Qz23b9 Qz23ba Qz23bc Qz23bd Qz3 Qz1 Qz150 Qz44f Qz197 Qz378 Qz414 Qz41a Qz67 Qz389 Qz5 Qz10cb Qz159 Qz173 Qz4f.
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
Import Qz21bf Qz223b Qz235a Qz2384 Qz21c2 Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2351 Qz2360 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz2070 Qz63 Qz68.
Import Qz479 Qz4a Qz473.
Import Qz2375 Qz1c1d.
Import Qz2389.
Import Qz1b51 Qz872 Qz1c1e Qze6a Qz1ac0 Qz6f5 Qz2382 Qz2388 Qze0 Qz15ea Qz2e9 Qz2383.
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
reached Qz1e.entry_call start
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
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
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_op_create)h ->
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
Import Qz2377 Qz21bf Qz2378 Qz237e Qz2244 Qz21c2 Qz2243 Qz2362 Qz21bb Qz2351 Qz2381 Qz2240 Qz2238 Qz1f39 Qz8b7 Qz1b56 Qz3 Qz1 Qz1197 Qz44f Qz4a Qzde Qzfc Qz8b1 Qz480 Qz23 Qz1ebf Qzd52 Qz12bc Qz1aff Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qze3 Qz5 Qz1e Qz173 Qz63 Qz4f.
Import Qzd4.
Import Qz2383 Qz2375 Qz1c1d.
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
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->target_location s ev msg bs ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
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
Import Qz223b Qz235a Qz2384 Qz21c2 Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz235c Qz223e Qz2351 Qz2360 Qz21c0 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz188a Qz44f Qzde Qz2c8 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz18 Qzdf7 Qze89 Qz2ac Qz5d5 Qz31e Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qzf73 Qz173 Qz2070 Qz63 Qz68.
Import Qz479 Qz4a Qz473.
Import Qz2375 Qz1c1d.
Import Qz23bf Qz23c0 Qz23b6 Qz1c22 Qz1c1e.
Import Qz1aff Qz3c9 Qz21bf.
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
reached Qz1e.entry_call start main sys ->
reached main sys(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz2389.creation_cut early second,h)=(r,pre) ->launch_flow r ->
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
Import Qz23b8 Qz23be Qz23bd Qz23c1 Qz2375 Qz23b7 Qz21c2 Qz2243 Qz21bb Qz2351 Qz222b Qz2238 Qz1f39 Qz8b7 Qz3 Qz17c Qz450 Qz188a Qz44f Qz1a9 Qzde Qz127b Qz23 Qzd52 Qz1be1 Qz41a Qz477 Qzf45 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz44e Qz5 Qz1e Qz63.
Import Qz1aff Qz3c9 Qz21bf.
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
reached Qz1e.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz2389.creation_cut early second,h)=(r,pre) ->launch_flow r ->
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
End Qz23c2.

Module Qz23c3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qz2350 Qz182f Qz1f47 Qz22e0 Qz2352 Qz236b Qzf0c Qzd4 Qz1376 Qz3d1 Qz378 Qz1374 Qz6f5 Qz1596.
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
End Qz23c3.

Module Qz23c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21bc Qz236f Qz21ba Qz2350 Qz20b3 Qz20b2 Qz2353 Qz2395 Qz205f Qz23a8 Qz2393 Qz21c2 Qz2243 Qz2362 Qz2394 Qz21bb Qz2392 Qz2234 Qz236a Qz1f39 Qz21a8 Qz236b Qz1f3a Qz1f4d Qz8b7 Qz1b56 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qz1b3 Qzde Qz3d1 Qzfc Qz8b1 Qz480 Qz23 Qz1aac Qzd52 Qz133e Qz477 Qzf45 Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz159 Qz129f Qz63.
Import Qz12ab Qz23a5 Qz23af Qz23a9 Qz239f BBCopy Qze0 Qz127b.
Import Qz2351 Qz23c2 Qz2375 Qz235a Qz21bf Qz1aff Qz3c9 Qz68.
Import Qz4a Qz2373 Qz182f.
Import Qz23c3 Qz2352.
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
(Qz21ba.current_key h pre ev bs /\indexed_transfer_tables pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\log_between pre ev rec /\
(exists tail root stack,current_chain pre ev rec tail /\nested_frames root stack ((ev,rec)::tail) /\
(exists hp,heap_ptr_at pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\paid_tables bs pl rows n bo arr tx log buf msg fence first pre /\
upper_switch s pre ev rec /\
(forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i) /\
saves_on_push bs tx msg fence first ev rec tail s)) /\
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre /\
(forall prior,evaluate(Qz2389.creation_cut true second,h)=(None,prior) ->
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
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
Qzf45.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder (proj1(proj2 Old))):
paid_tables bs pl rows n bo arr tx log buf msg fence first (dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->copy_clear ev rec' watch ->
handler_outside ev rec' watch ->cellP (dec_clock x) ev rec' watch(memory (dec_clock x) watch) ->
paid_context (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
Qz2351.record_words (dec_clock x) pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(creation_prefix_closed (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell) Cls Hand Cell LayoutTick Init Seed Target). }
destruct(creation_site (dec_clock x) ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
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
End Qz23c4.

Module Qz23c5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1c6 Qz235a Qz2229 Qz21e6 Qze68 Qz48b Qzd4 Qz3 Qz2b5 Qz1ca Qz189e Qz188a Qzd7b Qz4a Qzde Qz51 Qz50 Qz2c8 Qz8c Qze50 Qz1b4b Qz1b44 Qz1b47 Qz477 Qz1bee Qz18 Qze6a Qze67 Qz48c Qz2ac Qz3d2 Qz54 Qz55 Qz3c6 Qz170f Qz5 Qz1577 Qz1895 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalRefund.
Context (ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

(* Keep the live message and the two output bounds as well as the
   continuation links. Refund and stack operations can change the bank. *)
Definition local_refund (s t:S):Prop:=
bank_words s t ev rec /\
gas_cell t ev 112=gas_cell s ev 112 /\
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) /\
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).

Lemma refund_join s t u:local_refund s t ->local_refund t u ->local_refund s u.
Proof.
intros((_ & O) & A & B & D & E & G & L)((X & O') & A' & B' & D' & E' & G' & L').
exact(conj(conj X(fun a H=>eq_trans(O' a H)(O a H)))(conj(eq_trans A' A)
(conj(fun i H=>eq_trans(B' i H)(B i H))(conj(eq_trans D' D)(conj(eq_trans E' E)
(conj(fun k H=>eq_trans(G' k H)(G k H))(fun a H=>eq_trans(L' a H)(L a H)))))))).
Qed.

Lemma refund_equal s t:state_frame t=state_frame s ->executing_stack_state s ev rec ->local_refund s t.
Proof.
intros F Live.
pose proof(f_equal (@memory _ _)F:memory t=memory s)as Mem.
refine(conj (bank_words_data s s t ev rec (f_equal (@memory_globals _)F)(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj (f_equal memaddrs F)(conj (f_equal be F)(conj _ _)))))).
- unfold gas_cell;now rewrite Mem.
- unfold gas_cell;now rewrite Mem.
- now rewrite (f_equal globals F:globals t=globals s).
- now rewrite Mem.
Qed.

Lemma refund_phrase_step stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
executing_stack_state s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->local_refund s t.
Proof.
intros Check M Live Run Flow.
destruct(creation_site s ev rec 112 Fr Gap Live eq_refl)as(Cls & _ & _ & _ & _ & Apart & _).
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fr (proj1 Live) Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj (light_checked_stack_keep s t s ev rec stmt fuel r Check M Fr Gap (conj Live(fun _ _=>eq_refl)) Run Flow)
(conj (stack_phrase_kept stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Cls Run Flow)
(conj _(conj D(conj B(conj _ W)))))).
- intros i I;refine(saved_phrase_cells stmt s t ev rec fuel r Check M Fr Gap Live Run Flow _ _).
left;exists i;split;[lia|reflexivity].
- intros k I;apply K;apply in_or_app;now right.
Qed.

Lemma refund_fields_step (s t:S):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i refund_frame_fields ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
executing_stack_state s ev rec ->local_refund s t.
Proof.
intros G D B Keep Live.
refine(conj (light_refund_keep s t s ev rec Fr Gap G Keep(conj Live(fun _ _=>eq_refl)))
(conj _(conj _(conj D(conj B(conj _ _)))))).
- unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;
cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia.
- intros i I;unfold gas_cell;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
cbn[refund_frame_fields List.In]in J;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- now rewrite G.
- intros a H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;lia|lia].
Qed.

Lemma refund_store_step (s t:S) dst val:
slot_write refund_frame_fields dst val=true ->executing_stack_state s ev rec ->evaluate(panLang.Store dst val,s)=(None,t) ->local_refund s t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ s ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(refund_fields_step s t(proj2(store_keeps_bindings _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(stored_word _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma refund_optional_step (s t:S):
mapped s ->executing_stack_state s ev rec ->evaluate(refund_if_charged,s)=(None,t) ->local_refund s t.
Proof.
intros M Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 3)(refund_if_charged)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(refund_fields_step s t Gl D B);[|exact Q].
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


Lemma refund_depth (s t:S) flag:
mapped s ->executing_stack_state s ev rec ->rejected_depth s t ev flag ->local_refund s t.
Proof.
intros M Live (_ & x & last & cm & depth & Site & Run & End & G & K & _).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:local_refund s x).
{ apply(refund_fields_step s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qze50.reached_byte_order _ _ _ _ Site)| |exact Live].
intros addr Safe;apply K;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto. }
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & Final).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Final)as(w & Cond & Push).
pose proof(refund_store_step x u (gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl (proj1(proj1 Wx)) A)as Wu.
pose proof(refund_store_step u v (gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl (proj1(proj1 Wu)) B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A Mx))as Mv.
pose proof(refund_optional_step v w Mv (proj1(proj1 Wv)) Cond)as Ww.
pose proof(refund_phrase_step reject_push_tail w last 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv)
(proj1(proj1 Ww)) Push Logic.I)as Wl.
exact(refund_join _ _ _ (refund_join _ _ _ (refund_join _ _ _ Wx Wu) Wv)
(refund_join _ _ _ Ww(refund_join _ _ _ Wl(refund_equal last t End(proj1(proj1 Wl)))))).
Qed.

Lemma refund_normal (en mid post fin y:S) flag value:
mapped en ->executing_stack_state en ev rec ->rejected_depth en mid ev flag ->
state_frame post=state_frame mid ->mapped post ->
evaluate(Qz1b4b.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->local_refund en y.
Proof.
intros M Live Depth Fp Mp Tail Fy.
pose proof(refund_depth en mid flag M Live Depth)as A.
pose proof(refund_equal mid post Fp (proj1(proj1 A)))as B.
pose proof(refund_phrase_step _ post fin 1 _ started_tail_checked Mp (proj1(proj1 B)) Tail Logic.I)as C.
exact(refund_join _ _ _ (refund_join _ _ _ A B)(refund_join _ _ _ C(refund_equal fin y Fy (proj1(proj1 C))))).
Qed.
End LocalRefund.
End Qz23c5.

Module Qz23c6.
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

Import Qz23c5 Qz2350 Qz205f Qz22e5 Qzd4 Qz17c Qz2ec Qz2ee Qz3c9 Qz3c8 Qz1893 Qz188b Qz188f Qz1899 Qz1a9 Qz4a Qz2c2 Qz1376 Qz3d1 Qz8b1 Qz18 Qz1374 Qz54 Qz1576 Qz170f Qz1828 Qz5 Qz3ca Qze63 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




(* The active bank may move, but the older packet data, continuation
   fields, message pointer and heap stay fixed on these local exits. *)
Lemma launcher_recover (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->
gas_cell t ev 112=gas_cell s ev 112 ->
(forall i,i=72 \/i=80 ->gas_cell t rec i=gas_cell s rec i) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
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
refine(launcher_local s t ev rec tail root stack bs tx msg fence first Chain N Prev (proj1 Live) Obs _ _ Extra Ptr
(launcher_low_marks s t tx hp Hp ltac:(lia) Hi Key Dom Be Low) Old).
- intros region R;exact(runtime_tables_heap_frame s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.

(* When the handler catches EvmErr the only driver invariant needed is
   at the next loop head. Recover the old spill links and suspended
   packets backwards through its write footprint. *)
Lemma catch_refund (start s t z u:S) exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->state_frame z=state_frame s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame t=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
exists ev rec,active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
local_refund ev rec s t.
Proof.
intros M Z Err Call T Post.
pose proof Post as(((B & _) & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & (ew & Empty) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor t ev rec Live)as Lo.
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact M).
destruct(caught_handler_body z u exn(proj1 Mz)Err Call)as(err & ls & last & v & _ & Arg & Body & End).
set(en:=set_locals ls(dec_clock z))in *.
assert(E:state_frame en=state_frame s)by exact Z.
assert(Fin:state_frame t=state_frame last)by exact(eq_trans T End).
pose proof(f_equal globals Fin:globals t=globals last)as FT.
pose proof(f_equal globals E:globals en=globals s)as FE.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty"] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Mz) _ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);rewrite <-FT;exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);now rewrite <-FT).
assert(Em:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);now rewrite <-FT).
destruct(exception_catalog_footprint en last ev rec err v Mz Em A Fr C Lo Gap Arg Body)as(Keys & Words).
destruct(exception_frame_keys en last ev rec err v [] eq_refl Mz Em A C Fr Gap Arg Body)as(_ & Away).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs s)by(now rewrite(f_equal (@memaddrs _ _) Fin:memaddrs t=memaddrs last),D,(f_equal (@memaddrs _ _) E:memaddrs en=memaddrs s)).
assert(Be:be t=be s)by(now rewrite(f_equal (@be _ _) Fin:be t=be last),Byte,(f_equal (@be _ _) E:be en=be s)).
assert(Glob:forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite FT,<-FE;exact(Keys k I). }
assert(Low:forall a,w2n a<scratchStart ->memory t a=memory s a).
{ intros a H;rewrite(f_equal (@memory _ _) Fin:memory t=memory last),<- (f_equal (@memory _ _) E:memory en=memory s);now apply Words. }
assert(High:forall a,handler_outside ev rec a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal (@memory _ _) Fin:memory t=memory last),<- (f_equal (@memory _ _) E:memory en=memory s);now apply Away. }
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Obs:observed_equal s t ev rec).
{ intros a (Watch & Done);apply High;split;[|exact Done].
intros i I;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)| |].
- change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;lia. }
unfold active_child in A;rewrite FE in A,C.
exists ev,rec;refine(conj A(conj C(conj(conj Live Obs)(conj _(conj _(conj Dom(conj Be(conj Glob _)))))))).
3:{ intros a B;apply Low;lia. }
2:{ intros i I;exact(High _ (proj2(short_saved_words ev rec i Fr Gap I))). }
- unfold gas_cell;apply High;split.
+ intros i I Eq;apply offset_equal in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma refund_launcher (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
local_refund ev rec s t ->launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros Post A C ((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(launcher_recover start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.

Lemma launcher_catch (start s t z u:S) exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped s ->state_frame z=state_frame s ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame t=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
launcher_state bs tx msg fence first s ->launcher_state bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(catch_refund start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Call T Post)as(ev & rec & A & C & W).
exact(refund_launcher start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.
End Qz23c6.

Module Qz23c7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3b Qzd4 Qz1b3c Qz3 Qz1 Qz19d2 Qz4a Qzde Qz8b1 Qz480 Qze0 Qz18 Qz872 Qz701 Qz3d2 Qz185 Qz1cc Qz5 Qz149 Qzd3 Qzf73 Qz30f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma quiet_chain_frame {F} ev name tgt (u:state 64 F) n:
forall p tail s bound,paid_chain n p=Some tail ->caller_path started_mark tgt u p s ->
mapped s ->frame_record ev ->active_child s ev ->
(bound=true ->has_word s name(ev+n2w 240)%w) ->
exists z,caller_path started_mark tgt u tail z /\mapped z /\active_child z ev /\
(forall a,operand_safe ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->has_word z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj (fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _ (DecCall ?key ?sh ?f ?args ?q) _=>
destruct(operand_binding_price f)as[cost|]eqn:Price;[|discriminate Cut];
assert(Off:started_mark(DecCall key sh f args q)=false)by
(cbn[ started_mark ];destruct(bool_decide(f=strlit "generic_call"))eqn:Bad;[|reflexivity];apply bool_decide_spec in Bad;rewrite Bad in Price;discriminate Price);
destruct(path_binding_result _ _ _ _ _ _ _ _ _ Off Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:binding_reaches s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(paid_binding_frame s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(binding_tracks_to name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y (tracks_to name bound key f) Cut Next (mapped_preserved _ _ _ _ Run M) Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.

Definition quiet_after_msg op:=match operand_suffix op with Dec _ _ _ q=>q|p=>p end.

Lemma quiet_scan op:(op=244 \/op=250) ->
paid_chain 7(function_body(opcode_decl op))=Some(operand_suffix op) /\
operand_suffix op=Dec(strlit "msg")One(frame_slot 112)(quiet_after_msg op) /\
spine_keeps(strlit "msg")started_mark(quiet_after_msg op)=true /\
(op=250 ->scanned_to(strlit "to")7(function_body(opcode_decl op))false=true /\
spine_keeps(strlit "to")started_mark(quiet_after_msg op)=true).
Proof. intros[->| ->];vm_compute;repeat split;intros;try reflexivity;discriminate. Qed.

Lemma quiet_message_safe ev:frame_record ev ->operand_safe ev(ev+n2w 112)%w.
Proof.
intros(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia.
- left;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma quiet_operands {F}(h u:state 64 F)ev op tgt:
(op=244 \/op=250) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path started_mark tgt u(function_body(opcode_decl op))h ->
exists pm,gas_cell h ev 112=panSem.Word pm /\has_word u(strlit "msg")pm /\
(op=250 ->has_word u(strlit "to")(ev+n2w 240)%w).
Proof.
intros Op M Fr Ev Path.
destruct(quiet_scan op Op)as(Cut & Sh & KeepMsg & Scan).
destruct(quiet_chain_frame ev (strlit "to")tgt u 7 _ _ h false Cut Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
rewrite Sh in Here.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(gas_cell h ev 112)as[pm]eqn:Ptr.
assert(Cell:gas_cell z ev 112=panSem.Word pm)by(unfold gas_cell;rewrite Keep by exact(quiet_message_safe ev Fr);exact Ptr).
rewrite(frame_slot_read z ev 112 pm Ez (scalar_frame_access z ev 112 Mz Fr ltac:(lia) eq_refl) Cell)in Read.
injection Read as <-.
exists pm;split;[reflexivity|split].
- unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepMsg);apply lk_same.
- intro Static;destruct(Scan Static)as(Test & Kept).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest Kept).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Mask Test).
Qed.
End Qz23c7.

Module Qz23c8.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2371 Qz23c7 Qz2e9 Qz1cd Qzd7f Qzd4 Qz3 Qz1 Qzde Qz8b1 Qzf6a Qz480 Qz1b4b Qze0 Qz18 Qz872 Qz67 Qz2ac Qz10 Qzf57 Qz81 Qz54 Qz55 Qz1cc Qzf7 Qz5.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate source_work guest_table function_body.
Import asm.


Theorem checked_recipient_post {F} op(p:prog 64)(s t:state 64 F)ret:
p=function_body(opcode_decl op) ->(op=244 \/op=250) ->fst(started_parts p)=fst(started_parts(operand_suffix op)) ->
prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag post fin,evaluate(started_prefix p,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached p s(function_body guestFn_generic_call)en /\evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
(forall ev,frame_record ev ->active_child s ev ->exists pm,gas_cell s ev 112=panSem.Word pm /\quiet_recipient en ev pm) /\
quiet_generic_arguments en /\ (flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
state_frame post=state_frame mid /\mapped post /\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros Decl Kind Actual Cut M Run.
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:state_frame t=state_frame fin).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[|split;[exact Q|split]]]]]].
- intros ev Fr Active.
rewrite Decl in Path.
destruct(quiet_operands s site ev op _ Kind M Fr Active Path)as(pm & Slot & Key & To).
exists pm;split;[exact Slot|].
rewrite Actual in Args;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Look.
exact(quiet_actuals site op ev pm vs _ ls rt Kind Key To Args Look).
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.
End Qz23c8.

Module Qz23c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23c5 Qz222e Qzd4 Qz2c0 Qz1ca Qz1cb Qz188a Qz4a Qzde Qz8c Qze50 Qz1b44 Qz1b47 Qz1bee Qz18 Qze89 Qz48c Qz2ac Qz5 Qz86c Qz1b4e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Raised.
Context (ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).

Lemma refund_raised (s t:S) err:
mapped s ->executing_stack_state s ev rec ->
evaluate(reject_branch,s)=(Some(Exception evm_tag err),t) ->local_refund ev rec s t.
Proof.
intros M Live Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t err(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t err(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
pose proof(refund_store_step ev rec Fr Gap s u (gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Live A)as Wu.
pose proof(refund_store_step ev rec Fr Gap u v (gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl (proj1(proj1 Wu)) B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(refund_optional_step ev rec Fr Gap v w Mv (proj1(proj1 Wv)) Cond)as Ww.
pose proof(refund_phrase_step ev rec Fr Gap reject_push_tail w t 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv)
(proj1(proj1 Ww)) Push eq_refl)as Wl.
exact(refund_join ev rec _ _ _ (refund_join ev rec _ _ _ Wu Wv)(refund_join ev rec _ _ _ Ww Wl)).
Qed.

Lemma refund_throw (s t:S) err:
mapped s ->guest_arenas s ->executing_stack_state s ev rec ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->local_refund ev rec s t.
Proof.
intros M Ga Live Run.
pose proof Live as((Ev & Cur & (empty & Empty) & _) & _).
destruct(throwing_call_before_message s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Wu:local_refund ev rec s u).
{ apply(refund_fields_step ev rec Fr Gap s u Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qze50.reached_byte_order _ _ _ _ At)| |exact Live].
intros addr Safe;apply Mem;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto. }
enough(W:local_refund ev rec u last).
{ exact(refund_join ev rec _ _ _ Wu(refund_join ev rec _ _ _ W(refund_equal ev rec last t End(proj1(proj1 W))))). }
destruct Cases as[->| ->];[exact(refund_raised u last err Mu (proj1(proj1 Wu)) Branch)|].
assert(Gu:guest_arenas u)by(unfold guest_arenas,arena_pointers in *;rewrite Gl;exact Ga).
pose proof(proj1(proj1 Wu))as Sx.
assert(Ar:child_arena u rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(throw_launch_writes u last rec err Mu Gu Ar Branch)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom & _ & Be & _).
refine(conj(light_launch_throw_keep u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch)
(conj _(conj _(conj Dom(conj Be(conj _ _)))))).
- unfold gas_cell;apply Words;right;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros a H;apply Words;left;lia.
Qed.
End Raised.
End Qz23c9.

Module Qz23ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23c8 Qz2371 Qz23c9 Qz63 Qz1a9 Qz4a Qz220d Qz2338 Qz23c6 Qz2350 Qz23c5 Qz21dd Qz205f Qz21c2 Qz2229 Qzf0c Qzd4 Qz3 Qz188a Qzde Qze50 Qz8b1 Qz480 Qz1b4b Qz1b4d Qze0 Qz18 Qz872 Qz2c Qz2ac Qz1b65 Qzf57 Qz81 Qz54 Qz55 Qz1cc Qz5 Qz86c.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition prefix_ready bs tx msg fence first (s:S):Prop:=
launcher_state bs tx msg fence first s /\
exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state s ev rec.

Lemma prefix_ready_data bs tx msg fence first (s t:S):
memory_globals s=memory_globals t ->memaddrs t=memaddrs s ->be t=be s ->
prefix_ready bs tx msg fence first s ->prefix_ready bs tx msg fence first t.
Proof.
intros Eq D B (Old & e & r & Fr & Gap & Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
destruct Old as(Loc & Marks & Saved & Links).
refine(conj _(conj (mark_links_data s t tx (eq_sym Eq) D B Marks)(conj _ _))).
+ intros ev A;unfold active_child in A;rewrite Gl in A.
unfold target_location,gas_cell;rewrite Mem;exact(Loc ev A).
+ intros rec p(ev & top & tail & (A & C & Ch) & Edge).
rewrite Gl in A,C.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj (conj A(conj C Sp)) Edge)))))as((L & Out & Res) & Target).
split;[|unfold target_location,gas_cell;rewrite Mem;exact Target].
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
Definition quiet_normal_gap bs tx msg fence first (h y:S) op:Prop:=
let body:=function_body(opcode_decl op) in
exists pre en mid flag,evaluate(started_prefix body,h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached body h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\
(forall ev,frame_record ev ->active_child h ev ->exists pm,gas_cell h ev 112=panSem.Word pm /\quiet_recipient en ev pm) /\
quiet_generic_arguments en /\
(~prefix_ready bs tx msg fence first pre \/
(flag=ValWord(n2w 1) /\state_frame y=state_frame mid /\prefix_ready bs tx msg fence first en /\
~launcher_state bs tx msg fence first mid)).

Lemma quiet_normal_loss (start h t y:S) op value bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) ->
state_frame y=state_frame t ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~launcher_state bs tx msg fence first y ->quiet_normal_gap bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1b4b.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(prefix_ready bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qze50.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(launcher_same bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & (empty & Empty) & _).
pose proof(reject_depth en mid ev empty flag(proj1 Me) A Empty Call Reject)as Depth.
destruct(refund_normal ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail (eq_trans Exit End))
as((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low).
exact(launcher_recover start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.

Definition quiet_throw_gap bs tx msg fence first (h t:S) op exn:Prop:=
let body:=function_body(opcode_decl op) in
let err:=Some(Exception(strlit "EvmErr")exn) in
(evaluate(started_prefix body,h)=(err,t) /\~prefix_ready bs tx msg fence first t) \/
exists pre en mid,evaluate(started_prefix body,h)=(None,pre) /\
memory_globals pre=memory_globals en /\reached body h begin_generic en /\
quiet_generic_arguments en /\evaluate(begin_generic,en)=(err,mid) /\
state_frame t=state_frame mid /\~prefix_ready bs tx msg fence first pre.

Lemma quiet_throw_loss (start h t y z u:S) op exn bs pl rows n bo arr tx log buf address msg fence first lo:
mapped h ->(op=244 \/op=250) ->
evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached (function_body(opcode_decl op)) h begin_generic en ->guest_arenas en) ->
state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
~launcher_state bs tx msg fence first y ->quiet_throw_gap bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
set(body:=function_body(opcode_decl op))in *.
assert(Args:fst(started_parts body)=fst(started_parts(operand_suffix op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark [] body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts body))Qz1b4b.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(checked_throw op body h t exn Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & R & Qg & Call & End)].
- left;split;[exact Early|].
intros(Old & _);apply Bad.
exact(launcher_catch start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(prefix_ready_data bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qze50.reached_byte_order _ _ _ _ R)(eq_sym B)) Ready)as New.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & _).
pose proof(refund_throw ev rec Fr Gap en mid exn Me (Arena en R) Live Call)as W.
pose proof(refund_equal ev rec mid t End (proj1(proj1 W)))as Wt.
destruct(catch_refund start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e & r & Et & Ct & Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev & Cur & _).
unfold active_child in Et,Ev;rewrite Ev in Et;injection Et as <-;rewrite Cur in Ct;injection Ct as <-.
apply Bad;exact(refund_launcher start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post A C (refund_join ev rec _ _ _ W (refund_join ev rec _ _ _ Wt Wy)) Old).
Qed.
End Qz23ca.

Module Qz23cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22de Qz3 Qz1 Qz1c21 Qz1a9 Qz1b3 Qz1b0 Qz8c Qz480 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qz81 Qz54 Qz165f Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition launch_handler (s y:S)(Q:N->S->S->option(result 64)->Prop):Prop:=
exists pc (b:word 8) h t r,let en:=frame_call_state(before_selection s)pc in
let op:=w2n b in let body:=function_body(opcode_decl op) in
eval s(gas_load(strlit "ev")0)=Some pc /\
eval en frame_opcode_fetch=Some(ValWord(w2w b)) /\ ~priced_stack_at en b /\
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) /\
reached frame_iteration s frame_dispatch_call en /\reached frame_dispatch_call en body h /\
state_frame h=state_frame s /\evaluate(body,h)=(r,t) /\Q op h t r /\
((exists val,r=Some(panSem.Return val) /\state_frame y=state_frame t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\state_frame z=state_frame t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(frame_error_call,z)=(None,u) /\state_frame y=state_frame u)).

Lemma launch_handler_run (x y:S):mapped x ->record_launch x y ->launch_handler x y (fun _ _ _ _=>True).
Proof.
intros M (pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End).
set(s:=frame_call_state(before_selection x)pc)in *.
set(op:=w2n b)in *.
change(mapped s)in M.
assert(K:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by tauto.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_return _ s _ z op rv C Cen Hop DL Run)|exact(call_handler_return4 _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exists pc,b,h,t,(Some(panSem.Return v)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr (conj I _))))))))).
left;exists v;split;[reflexivity|now rewrite End].
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
exists pc,b,h,t,(Some(Exception(strlit "EvmErr")exn)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr (conj I _))))))))).
right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.

Import Qz2350 Qz23c6 Qz205f Qz55.

Import Qz23ca Qz86c Qz63 Qze3.

Definition handler_gap bs tx msg fence first (y:S) op (h t:S) (r:option(result 64)):Prop:=
let P:=launcher_state bs tx msg fence first in
P h /\~P t /\
((op=244 \/op=250) ->
(exists value,r=Some(panSem.Return value) /\quiet_normal_gap bs tx msg fence first h y op) \/
(exists exn,r=Some(Exception(strlit "EvmErr")exn) /\quiet_throw_gap bs tx msg fence first h t op exn)).

Lemma launch_handler_loss (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->record_launch x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached frame_iteration x begin_generic en ->guest_arenas en) ->
let P:=launcher_state bs tx msg fence first in
P x ->~P y ->launch_handler x y (handler_gap bs tx msg fence first y).
Proof.
intros M Launch Post Arena P Good Bad.
destruct(launch_handler_run x y M Launch)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & _ & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(launcher_same bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v & _ & Fin)|(exn & z & u & _ & Z & Err & Catch & Fin)].
- exact(launcher_same bs tx msg fence first t y Fin Ok).
- exact(launcher_catch start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
(mapped_preserved _ _ _ _ Hr Mh) Z Err Catch Fin Post Ok). }
split;[exact Lost|intro Op].
destruct Suffix as[(v & -> & Fin)|(exn & z & u & -> & Z & Err & Catch & Fin)].
- left;exists v;split;[reflexivity|].
exact(quiet_normal_loss start h t y (w2n b) v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr Fin Post Bad).
- right;exists exn;split;[reflexivity|].
exact(quiet_throw_loss start h t y z u (w2n b) exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr
(fun en R=>Arena en (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path R))) Z Err Catch Fin Post Bad).
Qed.
End Qz23cb.

Module Qz23cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21bf Qz21c0 Qz222a Qz2230 Qz2e9 Qz1b56 Qzd7f Qz3 Qz1 Qz1a9 Qzfc Qz480 Qz1c1b Qz1bec Qz1c1a Qz1bed Qze0 Qz18 Qz2c Qz10 Qz81 Qz54 Qz55 Qz165f Qz5 Qzc Qz1b4c.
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
Import Qze6b Qz21be Qz21bf Qz1cfe Qz21c0 Qz222a Qze68 Qz3 Qz712 Qz1 Qzde Qze50 Qz1b4b Qz1b44 Qz1aff Qz1b26 Qz1c1b Qz1bec Qz477 Qz1c29 Qz18 Qze6a Qz48c Qz2ac Qz40 Qz1c Qz81 Qz54 Qz55 Qz491 Qz5 Qz8f.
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
assert(NR:Qz8f.normal_or_return(@None(result 64)))by(cbn;auto).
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
(last=m \/evaluate(Qz1b4b.after_started,m)=(r,last)) ->launch_flow r ->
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
End Qz23cd.

Module Qz23ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze0 Qz1f3c Qz23cc Qz23cd Qz222a Qz2229 Qz2230 Qz1b56 Qz3 Qz2c0 Qz1 Qz2c2 Qzde Qzfc Qz8b1 Qz1b4b Qz1b26 Qz1c1b Qz1bec Qz1bed Qz477 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qz5 Qz86c Qz63 Qzf0.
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
evaluate(pay,u)=(None,m) ->evaluate(Qz1b4b.after_started,m)=(r,last) ->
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
pose proof(Qz1b4b.started_skip _ _ _ Key Tail)as ->.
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
falls_through test=true ->reached body h (Seq test Qz1b4b.after_started)u ->
evaluate(Seq test Qz1b4b.after_started,u)=(r,last) ->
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
End Qz23ce.

Module Qz23cf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23cd Qz23c5 Qz3 Qz712 Qz1 Qz188a Qzde Qz1b44 Qz1b26 Qz1c1b Qz1bec Qz1c29 Qz18 Qz40 Qz1c Qz491 Qz5 Qz8f.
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
assert(NR:Qz8f.normal_or_return(@None(result 64)))by(cbn;auto).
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
End Qz23cf.

Module Qz23d0.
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

Import Qz23c6 Qz2350 Qz23c5 Qz205f Qz23cf Qz188a Qz1a9 Qzde Qz8b1 Qz1b4b Qz1c1b Qz1bec Qz18 Qz54 Qz5.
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
End Qz23d0.

Module Qz23d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz23a9 Qz236c Qz23c5 Qz23c9 Qz1f3c Qz23cf Qz2229 Qz1b56 Qz3 Qz1 Qz188a Qzde Qze50 Qz1b4b Qz1b26 Qz1c1b Qz1bec Qz1bed Qz477 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qz5 Qz86c Qz63 Qzf0.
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
evaluate(pay,u)=(None,m) ->evaluate(Qz1b4b.after_started,m)=(r,last) ->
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
pose proof(Qz1b4b.started_skip _ _ _ Key Tail)as ->.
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
falls_through test=true ->reached body h (Seq test Qz1b4b.after_started)u ->
evaluate(Seq test Qz1b4b.after_started,u)=(r,last) ->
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
End Qz23d1.

Module Qz23d2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz23a1 Qz222d Qz235a Qz21c2 Qz2243 Qz2362 Qz21bb Qz223a Qz235c Qz223e Qz2363 Qz21c0 Qz222b Qz2238 Qz21c1 Qz1f39 Qz2237 Qz8b7 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz1899 Qz188a Qz44f Qz4a Qzde Qz2c8 Qz127b Qz23 Qzd52 Qz477 Qz1bee Qzf21 Qzf45 Qz1300 Qz18 Qzdf7 Qze89 Qz12fe Qz2ac Qz239f Qz5d5 Qz31e Qz81 Qz54 Qz55 Qz1cc Qze3 Qz5 Qz1cbf Qz1e Qzf73 Qz173 Qz2072 Qz2070 Qz63 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Lemma length_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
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
reached Qz1e.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(before_expansion(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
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
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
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
End Qz23d2.

Module Qz23d3.
Import Qz54.
Import Qzd7f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
Import Qz2397 Qz2399 Qz176 Qz120 Qz12ef Qz871 Qze0a Qz480 Qzf73 Qze0 Qz2c Qz1d2.
Import Qz239c Qz1333 Qz2e9 Qzfc Qz81 Qz496 Qz2b5 Qz2c8 Qz17b ProtectedGlobal Qz61c Qz86f Qze3 Qz2ac Qz3e4 Qz17c Qzd7b Qz68.
Import Qz239d Qz702 Qz872.
Import Qz23ac Qz239e Qzfa1 Qz2c5 Qzf60 Qzf98 Qza1 Qze75 Qzf7.
Import Qz239f Qzf6a Qzf59 Qz1cc.
Definition output_keys:=[strlit "out_start";strlit "out_size"].
Definition output_sat key name tail:prog 64:=DecCall(strlit key)One(strlit "sat_word")[Var Local(strlit name)]tail.
Definition output_site op:=output_sat "os" "out_start"(output_sat "osz" "out_size"(started_site(operand_suffix op))).
Definition offset_sat_mark(p:prog 64):=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "os")|_=>false end.
Example after_expansion_converts op:op=244 \/op=250 ->
prefix_target offset_sat_mark output_keys(after_paid_expansion op)=Some(output_site op).
Proof. intros[->| ->];reflexivity. Qed.
Import Qz86f Qz82 Qz17a Qz872 Qz318 Qze1 Qz870.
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
End Qz23d3.

Module Qz23d4.
Import Qzf6b Qz54.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qz2396 Qzfa0 Qz1c6 Qz51 Qz8c Qze93.
Import Qz2397 Qz2399 Qz176 Qz120 Qz12ef Qz871 Qze0a Qz480 Qzf73 Qze0 Qz2c Qz1d2.
Import Qz239c Qz1333 Qz2e9 Qzfc Qz81 Qz496 Qz2b5 Qz2c8 Qz17b ProtectedGlobal Qz61c Qz86f Qze3 Qz2ac Qz3e4 Qz17c Qzd7b Qz68.
Import Qz239d Qz702 Qz872.
Import Qz23ac Qz239e Qzfa1 Qz2c5 Qzf60 Qzf98 Qza1 Qze75 Qzf7.
Import Qz239f Qzf6a Qzf59 Qz1cc.
Import Qz23d3.
Import Qz6f5 Qz23ad.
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
End Qz23d4.

Module Qz23d5.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.
Import words.
Import panProps.
Import Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import Qz327 Qz328 Qz8c Qzef Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz4a5.
Import Qz32b.
Import Qz18 Qz63 Qz76.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Import asm.
Import Qz327 Qz328 Qz8c Qzef Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz32b.
Import Qz42.
Import Qz4f9 Qz318 Qz4a6 Qz3b7 Qz3b8 Qz44a.

Import Qz176d Qz1cd Qz86c Qz480.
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
exists ls rt,Qz81.entry_call s(strlit "generic_call")args begin_generic ls rt /\t=set_locals ls(dec_clock s).
Proof.
intros C X R;destruct(generic_next (DecCall k sh(strlit "generic_call")args b) _ _ eq_refl R)as(q & u & Step & More).
pose proof(child_code _ _ _ _ C Step)as Cu.
inversion Step;subst.
- match goal with E:Qz81.entry_call _ _ _ ?body _ _ |- _=>
assert(Eq:body=begin_generic)by(destruct E as(vs & _ & L & _);rewrite C in L;exact(generic_body_lookup _ _ _ _ L));subst body end.
do 2 eexists;split;[eassumption|symmetry;exact(no_generic_reentry _ _ Cu More)].
- exfalso;exact(generic_excluded _ _ _ Cu X More).
Qed.

Lemma generic_binding_tail {F} k sh f args b(s t:state 64 F):
code s=guest_table ->outside_generic f=true ->
reached (DecCall k sh f args b)s begin_generic t ->
exists body ls rt v z,Qz81.entry_call s f args body ls rt /\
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
Import Parameters.
Import BBCopy Qz23a3 Qz23a1 Qz236c Qzea Qzd4 Qz3 Qz17c Qz23d3 Qzf98 Qz3e4 Qzde Qz8b1 Qz480 Qz23d4 Qz127b Qze0 Qz18 Qz872 Qz2ac Qz239f Qz23ad Qz23d5 Qz81 Qz6f5 Qz1cc Qz239e Qz23ac Qzf7 Qze3 Qzfb4 Qz5 Qz86c Qz63 Qz68.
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
{ unfold gas_cell;rewrite Keep;[exact Length|intro Eq;apply Qz68.offset_equal in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }

change(saturated_operand i j k l=n2w 0 \/w2n(saturated_operand a b c d)+w2n(saturated_operand i j k l)<=w2n(theWord(gas_cell site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qz23d6.

Module Qz23d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21bc Qz2359 Qz235a Qz205f Qz223f Qz235f Qz2234 Qz2238 Qz1f39 Qz21a8 Qz1f4d Qz8b7 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qz1b3 Qzde Qz8b1 Qz480 Qz23 Qz1aac Qzd52 Qz133e Qz477 Qz18 Qz1374 Qz2c Qz2ac Qz5d5 Qz81 Qz54 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz63 Qz68.
Import Qz2360 Qzf45 Qz2364 Qz2363 Qz2243 Qz2350 Qz236a Qz129f Qz1f3a Qz3d1 Qz188b Qz1376.
Import Qz2353 Qz236b Qz2352 Qz20b2 Qz20b3.
Import Qz23a1 Qz23d2 Qz23d6 Qz236c Qz236f Qz2370 Qz86c Qz127b BBCopy Qz159.
Import Qz21bb.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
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
Qzf45.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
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
End Qz23d7.

Module Qz23d8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz236f Qz3 Qz318 Qz319 Qz2db Qz18 Qz5be Qz2ac Qz7c1 Qz3ab Qzc54 Qz159 Qz4f.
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
End Qz23d8.

Module Qz23d9.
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
Import Qz2373 Qz21ff Qz182f Qz1f3a Qz11dc Qz4a Qz1c74 Qz1323 Qz1321 Qz12fe Qz670 Qz6a5 Qz159 Qz129f Qz8c5 Qz4f.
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
End Qz23d9.

Module Qz23da.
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
Import Qz2373 Qz236f Qz23d8 Qz23d9 Qz1f3a Qzd4 Qz3 Qzde Qz8b1 Qz18 Qz12fe Qz2ac Qze62 Qze5f Qz81 Qz55 Qz5 Qz86c Qz159 Qz129f.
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
End Qz23da.

Module Qz23db.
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
Import Qz2373 Qz236f Qz23d8 Qz23d9 Qz1f3a Qzd4 Qz3 Qzde Qz8b1 Qz18 Qz12fe Qz2ac Qze62 Qze5f Qz81 Qz55 Qz5 Qz86c Qz159 Qz129f.
Import Qz23da Qz1cb4 Qz1c78 Qz3de Qzd7b Qz1e Qz23 Qze3 Qz6f5 Qz480 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma startup_safe input ctxt s0 k op h en t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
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
End Qz23db.

Module Qz23dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22de Qz3 Qz1 Qz1c21 Qz1a9 Qz1b3 Qz1b0 Qz8c Qz480 Qz1c1a Qz18 Qz2c Qz10 Qz15af Qz81 Qz54 Qz165f Qz5 Qzc.
Import Qz236f Qz1b65 Qz3d1 Qzd4 Qz2ac Qz2358 Qz2353 Qz188a Qz63 Qze3 Qz236b Qz23d7 Qz23cb Qz2350 Qz23ca Qz1cc Qz86c Qzf57 Qz1b4b Qz477 Qz55.
Import Qz2371 Qz8b1.
Import Qz2373 Qz2370 Qz2092 Qz236c BBCopy Qzf68.
Import Qz23da Qz1310 Qz12fe Qz8b7.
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
{ rewrite B1,B0;exact(Qze50.reached_byte_order _ _ _ _ R). }
split.
+ exact(quiet_child_done pre en mid ev rec tail root stack bs tx msg fence first hp
(path_mapped _ _ _ _ M Here) Data D B Hp Tx Msg Hi Marks Entry BadHeap).
+ exact(changed_on_startup pre en mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
ev rec tail root stack (path_mapped _ _ _ _ M Here) Data D B IxPre OrderPre Marks
(indexed_handles_frame y mid _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) Post) Entry BadHeap).
- exfalso;exact(Fail(Ready _ _ Early eq_refl)).
- exfalso;exact(Fail(Ready _ _ Pre Logic.I)).
Qed.

Import Qz23db Qz1e.

Definition remaining_launch bs tx msg fence first y op h t r :=
(op=240 \/op=245 \/op=241 \/op=242) /\handler_gap bs tx msg fence first y op h t r.

Lemma exclude_quiet_launch input ctxt s0 k (s y:S) bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) frame_iteration s ->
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
End Qz23dc.

Module Qz23dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23cc Qz23ce Qz23c6 Qz2350 Qz23c5 Qz205f Qz23d0 Qz23d1 Qz23ca Qz1b56 Qz3 Qz1a9 Qze50 Qzfc Qz1c1b Qz1bec Qz1bed Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qz5 Qz86c Qz63.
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

Import Qz23dc Qz23cb Qz480 Qz1b3 Qze3.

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
End Qz23dd.

Module Qz23de.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21bc Qz236f Qz21ba Qz2350 Qz20b3 Qz20b2 Qz2353 Qz2395 Qz205f Qz23a8 Qz2393 Qz21c2 Qz2243 Qz2362 Qz2394 Qz21bb Qz2392 Qz2234 Qz236a Qz1f39 Qz21a8 Qz236b Qz1f3a Qz1f4d Qz8b7 Qz1b56 Qzd4 Qz3 Qz188a Qz44f Qz1a9 Qz1b3 Qzde Qz3d1 Qzfc Qz8b1 Qz480 Qz23 Qz1aac Qzd52 Qz133e Qz477 Qzf45 Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2 Qz159 Qz129f Qz63.
Import Qz12ab Qz23a5 Qz23af Qz23a9 Qz239f BBCopy Qze0 Qz127b.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration (dec_clock x) ->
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
Qzf45.root_driver_memory (dec_clock x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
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
End Qz23de.

Module Qz23df.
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
Import Qz236f Qz2358 Qz21b8 Qz2353 Qz1f3f Qzd4 Qz3 Qz188a Qzde Qz3d1 Qz8b1 Qz18 Qz1374 Qz1b65 Qz5d5 Qz18bd Qz3dc Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz86c Qz63.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_frame_start) entry ->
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
End Qz23df.

Module Qz23e0.
Import Qz31e Qz2ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ba Qz18c0 Qz172e Qz18bd Qz3dc Qz1e Qze1 Qz81 Qz1010 Qz18b6 Qz32a Qz8b3 Qz17c Qze3 Qz123d Qz18 Qz3 Qz5 Qzde.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Import Qz1952 Qz18be Qz1b5b Qz8b1 Qz4a Qz150a Qz1232 Qz123e Qz1b5f Qz710 Qz172f Qze89 Qz17c.
Import lemmas.

Theorem paid_emitter_band input ctxt s0 k p q x args b ls rt ev floor addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz1e.entry_call start prologue p ->active_child p ev ->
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
destruct(quiet_call_finishes_as_return u t _ _ _ _ _ r Cu ProofBatch0081.Qz1b5f.append_quiet Entry Run Flow)as(value & ->).
destruct(prologue_append_has_reached_emitter p u site xs Cp Visit Called)as(pr & caller & actual & locs & sh & Before & _ & Call & E & Inner).
set(en:=set_locals locs(dec_clock caller))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:fresh_logs_above en ev floor)by exact(Live pr caller actual Before Call).
destruct(emitter_append_live input ctxt s0 k en u site xs ev floor D C (reached_trans _ _ _ _ _ _ Root To) Fr Fresh Low Inner Called)
as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
destruct(ProofBatch0081.Qz1b5f.append_arguments_at_prologue p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) Visit))as Key.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0077.Qz1952.decl eq_refl eq_refl)as(w & -> & Read & Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0077.Qz1952.decl eq_refl eq_refl)as(log & _ & _ & Log).
apply(append_with_spare_slot (set_locals als(dec_clock u))t ev log l data (n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity) Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.

Import Qz54 Qz186f.
Import Qz473 Qz172e Qz1010.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz3dc Qz172f Qzde Qz4a Qz1e Qze1 Qz81 Qz31e Qze3 Qz18bd Qz8b1 Qz5 Qz3 Qz18 Qz479.

(* The emitter's first append has spare capacity. Its reached writer frame follows
   from the same move_ether footprint used for the prologue's direct move call. *)
Theorem paid_prologue_band input ctxt s0 k p z outcome child floor a lower :
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
let start := set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child -> frame_record child -> fresh_logs_above p child floor ->
scratchStart <= w2n floor -> w2n floor < w2n child -> scratchStart <= w2n a ->
(w2n a <= w2n floor \/ w2n child <= w2n a) ->
evaluate (prologue,p) = (outcome,z) -> finish_or_error outcome -> lower <= clock z ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "move_ether") args ->
Qz81.entry_call x (strlit "move_ether") args b ls rt ->
evaluate (b,set_locals ls (dec_clock x)) = (r,y) -> finish_or_error r -> lower <= clock y ->
forall w, (w=a \/ w2n floor < w2n w) -> memory y w = memory x w) ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "run_precompile") args ->
Qz81.entry_call x (strlit "run_precompile") args b ls rt ->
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
End Qz23e0.

Module Qz23e1.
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
Import Qz236f Qz21b6 Qz2353 Qz236c Qz21b2 Qz2352 Qz236b Qzd4 Qz3 Qz2ec Qz188b Qz188f Qz4a Qzde Qz3d1 Qz8b1 Qz23 Qz378 Qz3de Qz1beb Qz18 Qz2ac Qze5f Qz81 Qz54 Qze3 Qz5 Qz1e Qz1c71 Qz18ac Qz3ca Qz86c Qz1349 Qz68.
Import Qz23df Qz23e0 Qz172e Qz17a Qz2c2 Qz5d5 Qz3dc Qz18bd Qz1973 Qzc Qz8b3 Qz1 Qz17c Qz3e4 Qz1218 Qz616 Qz197b Qz197a Qze1 Qz31e.
Import Qz473 Qz186f Qz2370 Qz479.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Even if a precompile has run and marked the new frame done, the
   suspended frames and the links of the active record are observable. *)
Lemma paid_start_links input ctxt s0 k lower (s t:S) child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
unpaired_releases_from Qz1e.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1e.entry_call (set_clock k s0) lower ->
lower<=clock t ->
reached Qz1e.entry_call (set_clock k s0)(function_body guestFn_frame_start)s ->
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
assert(Target:b=precompile_dispatch)by(rewrite(Qz1218.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt s0 k site y args ls rt child a o v D
(Qze3.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(modexp_division_frame a Above)Eval Good). }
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
unpaired_releases_from Qz1e.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1e.entry_call (set_clock k s0) lower ->
lower<=clock t ->evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reached Qz1e.entry_call (set_clock k s0) begin_generic s ->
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
Import SourceSemantics Parameters.
Import Qz21b8 Qz21ba Qz21b9 Qz23cb Qz2350 Qz1f3c Qz23dd Qz23de Qz23ca Qz23dc Qz236b Qz1b56 Qz3 Qzfc Qz8b1 Qz480 Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz86c.
Import Qz2353 Qz23e1 Qz23df Qz2370 Qz236f Qz5d5 Qz63 Qz1b3 Qz1e Qz8b8 Qz3d1 Qzd4 Qz188a.
Import Qz23a9 Qz236c.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_iteration s ->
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
End Qz23e2.

Module Qz23e3.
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
Import Qzf64 Qz2370 Qz236f Qz2350 Qz236c Qz21c2 Qz2371 Qz2372 Qz2351 Qz182f Qz2352 Qz236b Qz1f3a Qzd4 Qzf69 Qz4a Qzde Qz3d1 Qz18 Qz2ac Qz55 Qz170f Qz1828 Qz5 Qzf68 Qz159.
Import Qz2373 Qz21b8 Qz21bb Qz8b1.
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
End Qz23e3.

Module Qz23e4.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz4a Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qzddd Qz8c5.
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
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[Qz8c5.tx_rows List.In];tauto.
- split;[exact Tables|split].
+ assert(Q:keeps_key(strlit "journal")after_init_name begin_generic=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 M) Q Reach)),
(f_equal snd E:globals en=globals pre);exact J.
+ destruct(Args sender recipient From To)as(Snd & Rec).
exists sender,recipient;auto.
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
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz2373 Qz2263 Qz2256 Qz1f3f Qz225b Qz10d5 Qzd54 Qzd4 Qz3 Qz17c Qz450 Qz150a Qz4a Qzde Qze50 Qz32a Qz8b1 Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz473 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz3dc Qz1ec8 Qze1 Qz31e Qz1d56 Qz81 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2 Qz6ac Qz8c5.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder anchor fence first /\
switch_heap en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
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
destruct(ProofBatch0089.Qz1f3f.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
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
split;apply Fields;cbn[Qz8c5.tx_rows List.In];tauto.
Qed.
End Qz23e5.

Module Qz23e6.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz4a Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qzddd Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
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
+ destruct Ty as(_ & _ & _ & Fields);split;apply Fields;cbn[Qz8c5.tx_rows List.In];tauto.
Qed.

Lemma paid_prologue_tables input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start begin_generic en ->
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
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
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
End Qz23e6.

Module Qz23e7.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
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
+ destruct Ty as(_ & _ & _ & Fields);split;apply Fields;cbn[Qz8c5.tx_rows List.In];tauto.
Qed.

Lemma paid_emit_tables input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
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
End Qz23e7.

Module Qz23e8.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz3c9 Qz3c8 Qz18ac Qze63 Qz18a1 Qz3db Qz23e7 Qz3de Qz2ee Qz3e4 Qzf2 Qz3d3 Qze1 Qz2c2 Qz4f.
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
End Qz23e8.

Module Qz23e9.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz23e7 Qze68 Qz60d Qz197f Qz18bd Qz1b5b Qz8b3 Qz172f Qze1 Qz150a Qz123e Qze89 Qz1218 Qz479.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Lemma prologue_effect_shared:checked_effects prologue_mutates prologue=true.
Proof. vm_compute;reflexivity. Qed.

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Lemma paid_heap_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Ready x ->Ready y.
Proof.
intros E D B Init.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(paid_heap_growth pre bs pl rows n bo arr tx log builder msg fence first x y hp hp Init _).
constructor;first[assumption|unfold heap_ptr_at;rewrite G;exact Ptr|exact(conj(N.le_refl _)Lim)|now rewrite G|intros;now rewrite(f_equal fst E:memory y=memory x)].
Qed.

Lemma paid_prologue_writers input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Ready p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Ready t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Ready site(strlit "run_precompile")args) ->
Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Ready paid_heap_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F
(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl Prev) Body).
Qed.
End Prologue.
End Qz23e9.

Module Qz23ea.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz4f Qz6aa Qz1322 Qz1321 Qz1c74 Qz6a5 Qz129d Qz129f Qzd60 Qz670 Qzc0c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Lemma paid_heap_interval (x y:S) hp stop:
Ready x ->heap_ptr_at x hp ->heap_ptr_at y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->
FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->
memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ready y.
Proof.
intros (((h & old & fresh & warm & L) & Ix & Fld & Links) & Own & K & _)
H P Al Span BG TG D B Keep.
pose proof L as(Ptr & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(C:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory y a=memory x a).
{ intros a A;exact(Keep a (lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)
(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)). }
assert(Cold:forall a,lookup_layout_cell bs tx msg (old++fresh) a ->memory y a=memory x a).
{ intros a A;apply C;exact(lookup_layout_without_warm bs tx msg old fresh warm a A). }
pose proof(cold_layout_index_field x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm)as Field.
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
assert(Post:forall spec,List.In spec tx_rows ->linked_transaction_field y tx spec).
{ intros spec I.
destruct(Links spec I)as(q & row & Q & Slot & Row).
unfold heap_ptr_at in Q;rewrite H in Q;injection Q as <-.
destruct(row_binding_member x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(Field false spec row L I (Fit spec I)(conj Dom Slot)Row(proj1 Span)D B Cold)as((_ & Slt) & R).
exists stop,row;auto. }
split.
- split.
+ exists stop,old,fresh,warm;exact(runtime_lookup_layout_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C).
+ split.
* destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(Field false (Build_record_table 8 20 24 32) a L (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra (proj1 Span) D B Cold)as(As & Ar).
destruct(Field true _ b L Bin ltac:(change(72+8<=80);lia) Sb Rb (proj1 Span) D B Cold)as(Bs & Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))].
* split;[|exact Post].
apply(transaction_field_floor_frame x y tx Fld);intros spec I;pose proof(Fit spec I).
apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split.
+ intros owns R;exact(layout_reservations x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C owns(Own owns R)).
+ split;[|split;apply Post;cbn[tx_rows List.In];tauto].
intros i I;rewrite <-(K i I);apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
End Prologue.
End Qz23ea.

Module Qz23eb.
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
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5 Qz4a.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.


Import Qz1c7d Qz44f Qz1024 Qz1244 Qz1c81 Qz1245.
Local Opaque evaluate.
Import Qz120d Qz17c.
Import Qz1c82.

Import Qz1c86 Qz876 Qz6ad Qzc74 Qz32a.
Import Qz1c87 Qz1c8b Qz1960 Qz17a.
Import Qz1c8e.
Import Qz1c8f Qz17b Qzaf9 Qzafc.
Import Qz1c94 Qz1c95.
Import Qz1c96 Qz1c9b.
Import Qz1c9e Qz1c9c Qz121d.
Import Qz1c9f Qz1ca2 Qz1214.
Import Qz1ca9 Qz1ca8 Qz1968.
Import Qz1cb0 Qz122e Qz1cb2 Qz1cb1 Qz1c88 Qz1cac.
Import Qz1cb3.

Import Qz1cb4 Qz1f3e Qz3dc Qz1d56.

(* A paid prologue may have moved ether before calling the precompile.
   Take the allocation frontier at the dispatch itself. *)
Theorem paid_dispatch_word input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue s ->
reached prologue s precompile_dispatch head ->
active_child head child -> frame_record child ->
FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(precompile_dispatch,head)=(r,t) ->finish_or_error r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Name Ptr High Above Bound Run Flow.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1c87.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Qz1f3e.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_late input ctxt s0 k st D InitAt)as(base & Bs & Front & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(path_code _ _ C _ _ Root)as Code.
refine(dispatch_keeps_assertion head t r (word_points_to a(memory head a)) Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qz1218.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qz1218.bodyof name=Qz1212.bodyof name)by(unfold Qz1218.bodyof,Qz1212.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp',heap_ptr_at z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits handler z name (w2n hp) y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by exact HeadRooms.
assert(Caller:reached Qz1e.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz1212.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older head actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1e.entry_call start (precompile_dispatch) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals head h x pad)by exact RG.
assert(B:Qz1212.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older head actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz1212.bodyof b2R) handler a).
{ refine(blake_separated head actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
destruct(digit_order_in_attempt input ctxt s0 k st _ head D InitAt ToHead)as(ws & digitBase & Ws & Bs' & Fit).
rewrite (proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead)) in Bs'.
rewrite Bs in Bs';injection Bs' as <-.
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0084.Qz1cb4.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in head actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart head name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older head actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(recovery_older head actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p head)
(call_child p head _ actual _ als art Called Enter)) VisitZ).
- destruct(initialized_tail_header input ctxt s0 k st D InitAt)as(headerBase & Bs' & hdr & Header & Limit).
rewrite Bs in Bs';injection Bs' as <-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz1212.bodyof name) handler a).
{ refine(closed_above head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz23eb.

Module Qz23ec.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz23e7 Qze68 Qz60d Qz197f Qz18bd Qz1b5b Qz8b3 Qz172f Qze1 Qz150a Qz123e Qze89 Qz1218 Qz479.
Import Qz23ea Qz23eb Qz1956 Qz616 Qz2f2 Qz319 Qz450 Qz455 Qz8eb Qzad2 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).



Lemma paid_dispatch_tables input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(paid_heap_interval pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(precompile_dispatch,en) C ltac:(vm_compute;reflexivity) _ _ Run).
- exact(run_keeps_key _ _ (proj1 message_transaction_pointer)(precompile_dispatch,en) C ltac:(vm_compute;reflexivity) _ _ Run).
- intros a Above Below.
exact(paid_dispatch_word input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End Qz23ec.

Module Qz23ed.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz3c9 Qz3c8 Qz18ac Qze63 Qz18a1 Qz3db Qz23e7 Qz3de Qz2ee Qz3e4 Qzf2 Qz3d3 Qze1 Qz2c2 Qz4f.
Import Qz23e8 Qz23e9 Qz23ec Qz236f Qz23df Qz8b8 Qz172f Qz479.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).



Lemma paid_child_heap input ctxt s0 k lower (en t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
launch_rows en ->child_entry_mode false en t ev rec tail root stack ->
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
destruct(paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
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
exact(paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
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
Import SourceSemantics Parameters.
Import Qz21b8 Qz21ba Qz21b9 Qz23cb Qz2350 Qz1f3c Qz23dd Qz23de Qz23ca Qz23dc Qz236b Qz1b56 Qz3 Qzfc Qz8b1 Qz480 Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz86c.
Import Qz2353 Qz23e1 Qz23df Qz2370 Qz236f Qz5d5 Qz63 Qz1b3 Qz1e Qz8b8 Qz3d1 Qzd4 Qz188a.
Import Qz23e2 Qz23e3 Qz2373 Qz236c Qz21bb Qz159.
Import Qz23a9 Qz23ed Qz8b7 Qz23 Qz31e Qze50.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



Definition paid_residual bs tx msg fence first y op (h t:S) r:Prop:=
(op=240 \/op=245) /\handler_gap bs tx msg fence first y op h t r.

Lemma paid_residual_at input ctxt s0 k lower (s y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_iteration s ->
lower<=clock(snd(evaluate(frame_iteration,s))) ->
paid_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler s y (actual_launch bs tx msg fence first y) ->
launch_handler s y (paid_residual bs tx msg fence first y).
Proof.
intros D start U P Iter Time Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Rest & Gap) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj (conj _ (proj2 Rest)) End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre & u & target & ev & en & mid & value & Exec & Origin & Data & Ready &
Ret & Reach & Act & Eq & Gen & Out & Y & Addresses & Output & Rows & Switch & Bad).
destruct Switch as(rec & tail & root & stack & Chain & Entry & Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)
as(e & c & _ & _ & _ & Stack & _ & _ & _ & _ & (_ & Indexed & Journal & Low) & _ &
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Iter (reached_trans _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(proj2(paid_child_heap pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
input ctxt s0 k lower en mid ev rec tail root stack D U P (reached_trans _ _ _ _ _ _ Iter R)
(eq_trans Eq(eq_sym Data)) De Be (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ R)) Low Indexed Journal
Rows Entry Dt Bt))as Heap.
apply Bad.
exact(paid_switch_evidence pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first
(eq_trans Data(eq_sym Eq)) Chain Tables Rows Active (Output (Bound target u t value Origin Run)) Heap).
Qed.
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
Import Qz21b8 Qz21ba Qz21b9 Qz23cb Qz2350 Qz1f3c Qz23dd Qz23de Qz23ca Qz23dc Qz236b Qz1b56 Qz3 Qzfc Qz8b1 Qz480 Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz86c.
Import Qz2353 Qz23e1 Qz23df Qz2370 Qz236f Qz5d5 Qz63 Qz1b3 Qz1e Qz8b8 Qz3d1 Qzd4 Qz188a.
Import Qz23e2 Qz23e3 Qz2373 Qz236c Qz21bb Qz159.
Import Qz23a9 Qz23ed Qz8b7 Qz23 Qz31e Qze50.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Import Qz23ee Qz2376.

Definition creation_gap bs tx msg fence first op (h t:S) r:Prop:=
launcher_state bs tx msg fence first h /\~launcher_state bs tx msg fence first t /\
((op=240 /\creation_trace h t false r) \/ (op=245 /\creation_trace h t true r)).

Lemma creation_gap_at (s y:S) bs tx msg fence first:
mapped s ->launch_handler s y (paid_residual bs tx msg fence first y) ->
launch_handler s y (creation_gap bs tx msg fence first).
Proof.
intros M (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Op & Good & Bad & _) & End).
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
End Qz23ef.

Module Qz23f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21b8 Qz21ba Qz21b9 Qz23cb Qz2350 Qz1f3c Qz23dd Qz23de Qz23ca Qz23dc Qz236b Qz1b56 Qz3 Qzfc Qz8b1 Qz480 Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz55 Qze3 Qz5 Qz86c.
Import Qz2353 Qz23e1 Qz23df Qz2370 Qz236f Qz5d5 Qz63 Qz1b3 Qz1e Qz8b8 Qz3d1 Qzd4 Qz188a.
Import Qz23e2 Qz23e3 Qz2373 Qz236c Qz21bb Qz159.
Import Qz23a9 Qz23ed Qz8b7 Qz23 Qz31e Qze50.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Import Qz23ee Qz2376.

Import Qz23c4 Qz23ef Qz2375 Qz1c1d Qz1b0 Qz1c1f Qz1c22 Qze0 Qz1a9 Qz1b3.

Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition create_loss (s h t:S) second r:Prop:=
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\memory_globals pre=memory_globals u /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body(set_locals ls(dec_clock u)) /\
creation_outcome u(set_locals ls(dec_clock u))mid t r /\
prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.

Definition create_residual (s:S) op (h t:S) r:Prop:=
launcher_state bs tx msg fence first h /\~launcher_state bs tx msg fence first t /\
((op=240 /\create_loss s h t false r) \/ (op=245 /\create_loss s h t true r)).

Lemma reached_create_loss (s y:S):
creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
launch_handler s y (creation_gap bs tx msg fence first) ->
launch_handler s y (create_residual s).
Proof.
intros Setup (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached frame_dispatch_call (frame_call_state(before_selection s)pc)(creation_body second)h ->
creation_trace h t second r ->create_loss s h t second r).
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
End Qz23f0.

Module Qz23f1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz238f Qz238a Qz2375 Qz2376 Qz23c4 Qz23f0 Qz23cb Qz2350 Qz1649 Qz1c1f Qz2c2 Qz8b1 Qz1c1d Qze0 Qz18 Qz2c Qz2ac Qz81 Qz54 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).





Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(launcher_state bs tx msg fence first).

Definition sender_loss (s h t:S) second r:Prop:=
exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) /\state_frame pre=state_frame en /\
caller_path create_mark(creation_binding second)u(creation_body second)h /\
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt /\
reached(creation_body second)h gc_body en /\creation_outcome u en mid t r /\
Ready s h pre second /\evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ev,active_child pre ev ->sender_getter en mid ev bs o).

Lemma sender_loss_at (s h t:S) second r:
mapped h ->~Launch t ->
create_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
sender_loss s h t second r.
Proof.
intros M Bad (pre & u & ls & rt & mid & Exec & _ & Path & Entry & Site & Out & Setup).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(launcher_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- exfalso;apply Bad;exact(launcher_same _ _ _ _ _ en t(eq_trans (Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold active_child in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(sender_getter_run en mid ev msg bs o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

Definition sender_residual (s:S) op (h t:S) r:Prop:=
Launch h /\~Launch t /\
((op=240 /\sender_loss s h t false r) \/ (op=245 /\sender_loss s h t true r)).

Lemma reached_sender_loss (s y:S):
mapped s ->launch_handler s y (create_residual bs pl rows n bo arr tx log buf address msg fence first lo s) ->
launch_handler s y (sender_residual s).
Proof.
intros M (pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Good & Bad & Cases) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Site) Path)as Mh.
destruct Cases as[(Op & Trace)|(Op & Trace)].
- left;exact(conj Op(sender_loss_at s h t false r Mh Bad Trace)).
- right;exact(conj Op(sender_loss_at s h t true r Mh Bad Trace)).
Qed.
End Loss.
End Qz23f1.

Module Qz23f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz238a Qz2376 Qz238d Qz2382 Qz1b3c Qz1 Qz1c1f Qz2017 Qz150 Qz1b57 Qz7 Qz1c1d Qze0 Qz2c Qz81 Qz5 Qzfc2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import alist.
Import extra.

Lemma contract_formal (u:S) second ls rt key:
code u=guest_table ->has_word u(strlit "ca")key ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
has_word(set_locals ls(dec_clock u))(strlit "contract_address")key.
Proof.
intros C K (vs & A & Look & _).
assert(Args:creation_args second=List.map(fun k=>Var Local(strlit k))["endowment";"ca";"s";"n"])by(destruct second;reflexivity).
rewrite Args in A;cbn[List.map extra.OPT_MMAP eval]in A;rewrite K in A.
destruct(FLOOKUP(locals u)(strlit "endowment"))as[v|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "s"))as[a|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "n"))as[b|]in A;[|discriminate A].
injection A as <-.
unfold lookup_code in Look;rewrite C,create_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma contract_at_sender (en x z:S) val key:
caller_path account_mark sender_site x gc_body en ->
has_word en(strlit "contract_address")key ->
has_word(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")key.
Proof.
intros Path K;rewrite sender_shape in Path.
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(if_raise_skip _ _ _ _ _ Guard)as ->.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & _ & P2).
destruct(Qz1b57.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(caller_path_dec _ _ _ _ _ _ _ _ P3 eq_refl)as(m & _ & P4).
destruct(caller_path_dec _ _ _ _ _ _ _ _ P4 eq_refl)as(v & _ & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
apply bind_other;[discriminate|].
change(has_word x(strlit "contract_address")key);rewrite X.
do 2 (apply bind_other;[discriminate|]).
rewrite creation_set_retdata_shape in Clear.
unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear).
do 2 (apply bind_other;[discriminate|]);exact K.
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
Import Qz2376 Qz1 Qz19ce Qz19d2 Qz1c1d Qze0 Qz18 Qz2c Qz2ac Qz81 Qz5 Qz159 Qz1941 Qz4f.
Import Qz2389 Qz238a Qz23f2 Qz1c1f Qz1649 Qz2382 Qz54 Qzfc.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Definition ca_node second:=match first_mark ca_mark(creation_body second)with Some p=>p|_=>panLang.Skip end.

Lemma ca_shape second:
first_mark(fun p=>create_mark p ||ca_mark p)(creation_body second)=Some(ca_node second) /\
ca_mark(creation_binding second)=false /\ca_mark(ca_node second)=true /\
ca_node second=DecCall(strlit "ca")One(strlit "alloc")[panLang.Const(n2w 24)](bind_cont(ca_node second)) /\
spine_keeps(strlit "ca")create_mark(bind_cont(ca_node second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem ca_origin (h u:S) second:
mapped h ->caller_path create_mark(creation_binding second)u(creation_body second)h ->
exists x z ca,
caller_path (fun p=>create_mark p ||ca_mark p)(ca_node second)x(creation_body second)h /\heap_ptr_at x ca /\
memory z=memory x /\heap_ptr_at z(heap_next ca(n2w 24)) /\
(w2n ca<=w2n heap_limit ->w2n ca+24<=w2n(heap_next ca(n2w 24))) /\
w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
caller_path create_mark(creation_binding second)u(bind_cont(ca_node second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)) /\has_word u(strlit "ca")ca /\
reached(creation_body second)h(bind_cont(ca_node second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)).
Proof.
intros M P;destruct(ca_shape second)as(First & Different & Marked & Shape & Keep).
destruct(caller_path_split_gen create_mark ca_mark _ _ _ _ P)as[L|(nd & x & _ & To & Rest)].
{ pose proof(caller_path_first _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(caller_path_first _ _ _ _ _ To)as F;rewrite First in F;injection F as <-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof R as Site;rewrite Shape in Rest,Site.
inversion Rest as[Mk| | |k sh f args q s pc ls rt v z Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame x z _ _ _ _ _(proj1 Mx)Enter Ev)as(ca & nb & Hp & Av & -> & Mem & _ & _ & _ & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
exists x,z,ca;refine(conj To(conj Hp(conj Mem(conj Hn(conj Room(conj Lim(conj Path _))))))).
split.
2:{ exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Enter Ev S1 eq_refl)). }
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Path Keep);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma ca_cut_shape second:
before_mark(fun p=>create_mark p ||ca_mark p)(creation_body second)=creation_cut true second.
Proof. destruct second;reflexivity. Qed.

Theorem contract_allocation (h u x z:S) second ls rt val:
mapped h ->caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
caller_path account_mark Qz238a.sender_site x gc_body(set_locals ls(dec_clock u)) ->
exists prior ca,
evaluate(creation_cut true second,h)=(None,prior) /\heap_ptr_at prior ca /\
(w2n ca<=w2n heap_limit ->w2n ca+24<=w2n(heap_next ca(n2w 24))) /\
w2n(heap_next ca(n2w 24))<=w2n heap_limit /\
has_word(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")ca.
Proof.
intros M Path Enter Sender.
destruct(ca_origin h u second M Path)as(a & b & ca & To & Hp & _ & _ & Room & Limit & _ & LocalKey & _).
destruct(before_mark_frame _ _ _ _ _ To)as(prior & E & Frame).
rewrite ca_cut_shape in E.
exists prior,ca;refine(conj E(conj _(conj Room(conj Limit _)))).
- unfold heap_ptr_at;rewrite(f_equal globals Frame:globals prior=globals a);exact Hp.
- exact(contract_at_sender _ _ _ _ _ Sender
(contract_formal u second ls rt ca (proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path)))LocalKey Enter)).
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
Import Qz2382 Qze0 Qzfc Qz238a Qz238d Qz21c2 Qz3 Qz1 Qz1c1f Qz1c20 Qz2c2 Qzde Qz8b1 Qz1ebf Qz18 Qze89 Qz2c Qz2ac Qz81 Qz54 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Import Qz238f Qze89 Qz1b26.

Definition compare_args:=match after_sender with DecCall _ _ _ a _=>a|_=>[] end.
Lemma compare_shape:after_sender=DecCall(strlit "insufficient")One(strlit "u256_lt")compare_args gc_t1.
Proof. reflexivity. Qed.

Lemma compare_frame (s z:S) b ls rt r:
code s=guest_table ->Qz81.entry_call s(strlit "u256_lt")compare_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,z) ->state_frame z=state_frame s.
Proof.
intros C (vs & A & Look & _) Run.
assert(Fn:FLOOKUP guest_table(strlit "u256_lt")=Some(
[(strlit "a",Comb [One;One;One;One]);(strlit "b",Comb [One;One;One;One])],
(function_body guestFn_u256_lt,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(read_only_observation (fun x:S=>x) (fun _=>false) ltac:(intros f B;discriminate B)
(function_body guestFn_u256_lt) eq_refl (set_locals ls(dec_clock s)) z r C Run).
Qed.

Lemma compare_run (s t:S) r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->
exists u last,reached after_sender s gc_t1 u /\state_frame u=state_frame s /\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(gc_t1,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Flow Bind;rewrite compare_shape in Bind|-*.
enough(exists b ls rt z val last,Qz81.entry_call s(strlit "u256_lt")compare_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(gc_t1,set_var(strlit "insufficient")val(set_locals(locals s)z))=(r,last) /\
state_frame t=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ exists(set_var(strlit "insufficient")val(set_locals(locals s)z)),last.
refine(conj _(conj (compare_frame _ _ _ _ _ _ (proj1 M) Entry Run)(conj _(conj Tail End)))).
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1c20.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1c20.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ compare_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.

Import Qz1c29.
Lemma rejected_creation_shape:
gc_rej1=Seq cr_push(panLang.Return(panLang.Const(n2w 0))).
Proof. reflexivity. Qed.

Lemma rejected_creation_stops (s t:S):evaluate(gc_rej1,s)<>(None,t).
Proof.
rewrite rejected_creation_shape;intro E.
destruct(seq_split _ _ _ _ _ E)as[(m & _ & Run)|(Bad & _)];[|contradiction].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.

Definition creation_warming (s t:S) r:Prop:=
exists u last,reached after_sender s gc_rest1 u /\state_frame u=state_frame s /\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(gc_rest1,u)=(r,last) /\state_frame t=state_frame last.

Lemma split_comparison (s t:S) r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->
(exists u last,state_frame u=state_frame s /\evaluate(gc_rej1,u)=(r,last) /\state_frame t=state_frame last) \/
creation_warming s t r.
Proof.
intros M F E;destruct(compare_run s t r M F E)as(u & last & Visit & Eq & Keys & Run & Exit).
rewrite(proj2 gc_cut1)in Visit,Run.
destruct(seq_split _ _ _ _ _ Run)as[(m & Guard & Tail)|(_ & Guard)].
- pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(rejected_creation_stops u m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-.
right;exists u,last;exact(conj R(conj Eq(conj Keys(conj Tail Exit)))).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct F as[(v & ->)|(v & ->)];destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard;
destruct(negb _)in Guard;try solve[rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;discriminate Guard];
left;exists u,last;exact(conj Eq(conj Guard Exit)).
Qed.
End Qz23f4.

Module Qz23f5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1c6 Qz235a Qz2229 Qz21e6 Qze68 Qz48b Qzd4 Qz3 Qz2b5 Qz1ca Qz189e Qz188a Qzd7b Qz4a Qzde Qz51 Qz50 Qz2c8 Qz8c Qze50 Qz1b4b Qz1b44 Qz1b47 Qz477 Qz1bee Qz18 Qze6a Qze67 Qz48c Qz2ac Qz3d2 Qz54 Qz55 Qz3c6 Qz170f Qz5 Qz1577 Qz1895 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz23c5 Qz2376 Qz23f4 Qz238f Qz1c1f Qz81 Qze3 Qz1c29.

Lemma insufficient_refund (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) -> local_refund ev rec s t \/creation_warming s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs s);exact M).
pose proof(refund_equal ev rec s u Eq St)as A.
assert(Check:checked_effects(effect_function stack_effect 1)gc_rej1=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
pose proof(refund_phrase_step ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A)) Rej Fl)as B.
exact(refund_join ev rec s u t A(refund_join ev rec u last t B
(refund_equal ev rec last t Exit(proj1(proj1 B))))).
Qed.

Lemma creation_refund_exit (u en mid t post last:S) ev rec r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->launch_flow r ->
creation_outcome u en mid t r ->state_frame mid=state_frame last ->
local_refund ev rec post last ->local_refund ev rec post t.
Proof.
intros M Fr Gap Flow [(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)] E A.
- exact(refund_join ev rec post last t A(refund_equal ev rec last t (eq_trans Exit E)(proj1(proj1 A)))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
pose proof(refund_equal ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Run M).
pose proof(refund_phrase_step ev rec Fr Gap _ v w 1 _ started_tail_checked Mv (proj1(proj1 B)) Tail Flow)as C.
exact(refund_join ev rec post last t A(refund_join ev rec last v t B
(refund_join ev rec v w t C(refund_equal ev rec w t Exit(proj1(proj1 C)))))).
Qed.
End Qz23f5.

Module Qz23f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4f5 Qz23be Qz23bd Qz23f3 Qz2388 Qz2375 Qz2376 Qz23b2 Qz2389 Qz1649 Qz17c Qz1 Qz1b57 Qz19d2 Qz1386 Qz44f Qzfc Qz41a Qz1c1d Qze0 Qz18 Qz2c Qz2ac Qz81 Qz44e Qz5 Qz159 Qz4f.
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
destruct(Qz1b57.path_seq _ _ _ _ _ _ Path eq_refl)as(mid & Write & Tail).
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
assert(Ent:Qz81.entry_call en(ca_fn second)(ca_args second)p l sh)by(exists ws;auto).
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
End Qz23f6.

Module Qz23f7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qz159 Qzf01 Qzf21 Qz1386 Qzef6 Qzf0c Qze97 Qzf86 Qz54a Qz6f5 Qzc08 Qz4a Qz8b1 Qzd4 Qze96.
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
End Qz23f7.

Module Qz23f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4f5 Qz23be Qz23bd Qz23f3 Qz2388 Qz2375 Qz2376 Qz23b2 Qz2389 Qz1649 Qz17c Qz1 Qz1b57 Qz19d2 Qz1386 Qz44f Qzfc Qz41a Qz1c1d Qze0 Qz18 Qz2c Qz2ac Qz81 Qz44e Qz5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Import Qz23f6 Qz23f7 Qzf21 Qzf01 Qzde Qze99 Qz6f5 Qz4a Qzd4 Qzf86 Qzc08.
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
End Qz23f8.

Module Qz23f9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21bf Qz23f4 Qz238f Qz235a Qz21c2 Qz2243 Qz2362 Qz223a Qz2351 Qz2360 Qz2238 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qzde Qzd52 Qz7 Qz1b26 Qz18 Qze89 Qz2ac Qz81 Qz54 Qz55 Qz6f5 Qzf86 Qz5 Qz68.
Import Qz21bc Qz1c4d Qzf0d.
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

Definition warm_args:=[Var Local(strlit "contract_address"):exp 64].
Definition warm_call:=panLang.Call(Some(None,None))(strlit "warm_address")warm_args.
Definition after_warm:=match gc_rest1 with Seq _ rest=>rest|_=>panLang.Skip end.
Lemma warm_shape:gc_rest1=Seq warm_call after_warm.
Proof. reflexivity. Qed.

Theorem run_warm (x t:S) ev rec a ca:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
preserves_regions x t bs tx msg fence first /\Live ev rec a t /\record_words x t rec /\
(forall q,scratchStart<=w2n q ->memory t q=memory x q).
Proof.
intros M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write.
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz81.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a warm_args p l sh _
M Fr Gap Cls Before After (conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body I
(ex_intro _ ca(conj Arg Safe)))as((Wz & Dz & Lz) & Bg).
destruct(paid_warm_call x z ev warm_args p l sh val bs pl rows n bo arr tx log buf msg fence first ca
M Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split.
{ assert(Self:setup_context x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split|split]|exact(conj Bf Ga)].
- intros owns R;exists owns;auto.
- exact(conj(proj1(proj2 Wa))(conj(proj1(proj2(proj2 Wa)))eq_refl)).
- split;intros;assumption.
- exact Lx. }
pose proof(setup_warm_call x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a warm_args p l sh _
M Fr Gap Cls Before After Self Enter Body I(ex_intro _ ca(conj Arg Safe)))as Back.
intros owns R;destruct(proj1(proj1(proj1 Back)) owns R)as(more & Rz & Ext).
exists more;exact(conj(owning_state_frame z (set_locals(locals x)z) bs tx msg fence first more eq_refl Rz)Ext). }
split;[|exact(conj(record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)High)].
refine(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z (set_locals(locals x)z)
Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
Qed.

Definition warmed_run (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
creation_warming post last o ->warmed_run post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow (owns & R & Own) (u & final & At & Eq & Loc & Run & Exit).
pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite warm_shape in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w & Warm & Tail)|(_ & Bad)].
2:{ exfalso;pose proof Bad as B.
unfold warm_call in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(evm_free_sound(warm_call,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word;rewrite Loc by discriminate;exact Key).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
destruct(run_warm u w ev rec _ ca Mu Fr Gap Cls Before After KeyU SafeU Lu Warm)as(Pres & Lw & Rec & High).
destruct(Pres owns(owning_state_frame post u bs tx msg fence first owns Eq R))as(more & Rw & Ext).
exists u,w,final;refine(conj At(conj Eq(conj Warm(conj _(conj _(conj Lw(conj _(conj _(conj (ex_intro _ more(conj Rw(Ext ca 24 Own)))(conj Tail Exit)))))))))).
- rewrite warm_shape in At;exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm)).
- unfold has_word;rewrite(discard_call_locals _ _ _ _ Warm);exact KeyU.
- intros i I;
unfold gas_cell;rewrite <-(f_equal memory Eq:memory u=memory post);exact(Rec i I).
- intros q Q;rewrite <-(f_equal memory Eq:memory u=memory post);exact(High q Q).
Qed.
End Loss.
End Qz23f9.

Module Qz23fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23f9 Qz3 Qz1 Qz1c20 Qz18 Qze89 Qz2c Qz81 Qz54 Qz5 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Definition after_alive:=match after_warm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma alive_shape:after_warm=DecCall(strlit "alive")One(strlit "is_account_alive")warm_args after_alive.
Proof. reflexivity. Qed.

Theorem run_alive (s t:S) r ca:
mapped s ->has_word s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_warm,s)=(r,t) ->
exists ls z val last,
let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "alive")val(set_locals(locals s)z)in
reached after_warm s(function_body guestFn_is_account_alive)en /\
has_word en(strlit "addr")ca /\
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return val),z) /\
reached after_warm s after_alive post /\has_word post(strlit "contract_address")ca /\
evaluate(after_alive,post)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Key Flow Bind;rewrite alive_shape in Bind|-*.
enough(exists b ls rt z val last,Qz81.entry_call s(strlit "is_account_alive")warm_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One /\shape_of val=rt /\
evaluate(after_alive,set_var(strlit "alive")val(set_locals(locals s)z))=(r,last) /\
state_frame t=state_frame last)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
{ pose proof Entry as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v & ->)|(ex & ->)].
- destruct(Qz1c20.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & val & last & Entry & Run & Shape & Ty & Tail & End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(Qz1c20.dcall_exn _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z & Entry & [(Bad & _)|(val & last & Run & Shape & Ty & Tail & End)]).
+ exfalso;assert(Free:evm_quiet_fn(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(b,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ warm_args b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+ exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qz23fa.

Module Qz23fb.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz2125 Qz22f5 Qz8d7 Qz3 Qz17c Qz1 Qz44f Qz23 Qze2e Qz1c50 Qz18 Qz186f Qz185f Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz1e Qz159 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_paid_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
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
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz23.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qze3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz1c50.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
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
End Qz23fb.

Module Qz23fc.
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
Import Qz8c3 Qz1c6 Qz3 Qz1 Qz1c59 Qz23 Qz18 Qz186f Qze1c Qz2ac Qz5d5 Qz81 Qzf19 Qz54 Qz679 Qz203d Qze3 Qze97 Qz5 Qzf79 Qz1e Qz6a5 Qz1288 Qz12be.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Local Definition optional_tail_h:=after_account_mark(function_body guestFn_get_account_optional).
Theorem resident_high input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->table_resident_key_at en tx 8 20 target ->
has_word en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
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
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(block_lookup_high_ga input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Visit Where) Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qz23fc.

Module Qz23fd.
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
Import Qz8c3 Qz2224 Qz22f3 Qz3 Qz1 Qz44f Qz23 Qz1c50 Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz203d Qze3 Qze97 Qz12ad Qz5 Qzc08 Qz1e Qz6a5 Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem resident_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
paid_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=paid_effect bs pl rows n bo arr tx log builder msg fence first).
pose proof(@paid_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (Q s) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run (paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(paid_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member x tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read x y 8 "addr" tx (table_address item)addr (proj1 Mx) TG Slot A Mark)
as(en & fin & ret0 & Tab & Key & V & Entry & Body & Exit).
exact(paid_set bs pl rows n bo arr tx log builder msg fence first x y en fin _ _ _ R T Mx Entry Exit (or_intror(or_introl(proj2 Slot))) Tab Key V Body).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(paid_block_mark bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qz23fd.

Module Qz23fe.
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
Import Qz1280 Qz22f3 Qz12af Qz3 Qz1 Qz44f Qz23 Qz12bc Qz127e Qz18 Qz2ac Qz5d5 Qz81 Qz8b8 Qz129a Qz203d Qz5 Qz1e Qz8f2 Qz6a5 Qz1295 Qz12b2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.





Theorem resident_indexes input ctxt s0 k sys s t rv key lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor Low (R & C & Idx) Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=block_key_address bs).
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first main sys Ms
(fun x=>linked_code_cache x tx buf /\read_indexes x bs tx) _ _ _ _ s t key rv Site R Tk Bk Addr Run (conj C Idx)).
- intros x y _ E (A & B);exact(conj(linked_cache_state_frame x y _ _ E A)(read_indexes_state_frame x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark (Cache & _ & Bl).
pose proof(account_read_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf
(Build_record_table 8 20 24 32) "addr" a Rm Cache (or_introl eq_refl) eq_refl Mx A Mark)as Cy.
pose proof(transaction_read_keeps_block_index x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" a Rm Bl (or_introl eq_refl) Mx A Mark)as By.
destruct(returning_transaction_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 a (or_introl eq_refl) ltac:(cbn;lia) Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark (Cache & Ac & _).
pose proof(block_mark_keeps_account_index x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(block_account_mark_keeps_code_cache x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(returning_block_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read (Cache & Index).
pose proof(reached_return_time _ _ _ _ Hit)as End;rewrite Read in End;cbn[snd]in End.
exact(runtime_witness_read_indexes input ctxt s0 k sys x y lower bs pl rows n bo arr tx log builder msg fence first buf v
D Sys Hit U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.
End Qz23fe.

Module Qz23ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd65 Qz23fc Qz23fe Qz22f6 Qzf0c Qz3 Qz1 Qz44f Qz4a Qzde Qz12cd Qzf21 Qzdf7 Qz12fe Qz2297 Qz5d5 Qz81 Qz8b8 Qz6f5 Qz203d Qze3 Qz5 Qz670 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst guest_table evaluate.
Theorem resident_read_post input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let opt:=function_body guestFn_get_account_optional in
reached Qz1e.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
exists a b,linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b.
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
split;[split;[exact It|unfold Qz12cd.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(optional_child_rows_from_entry input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first child target sp
D At U P Low (conj F(conj B Align)) (conj R(conj Links(ex_intro _ floor(ex_intro _ rowA(ex_intro _ rowB(conj Fit Rows))))))
(or_intror Tk) Key (or_intror Bk) Sp Cap Run)as(_ & stop & a & b & _ & New).
exists a,b;split;[exact(proj1 It)|split;[exists stop;exact New|]].
assert(High:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(resident_high input ctxt s0 k en t target rv (child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Tk Key Sp);try assumption;rewrite frame_slot_offset by lia;lia. }
unfold child_message_links;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qz23ff.
