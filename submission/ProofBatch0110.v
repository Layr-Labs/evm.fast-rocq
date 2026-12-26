From Candidate Require Import ProofBatch0094 ProofBatch0107 ProofBatch0095 ProofBatch0097 ProofBatch0099 ProofBatch0102 ProofBatch0089 ProofBatch0053 ProofBatch0084 ProofBatch0006 ProofBatch0000 ProofBatch0069 ProofBatch0058 ProofBatch0066 ProofBatch0033 ProofBatch0007 ProofBatch0021 ProofBatch0018 ProofBatch0054 ProofBatch0035 ProofBatch0061 ProofBatch0001 ProofBatch0082 ProofBatch0034 ProofBatch0057 ProofBatch0045 ProofBatch0023 ProofBatch0039 ProofBatch0024 ProofBatch0003 ProofBatch0002 ProofBatch0013 ProofBatch0046 ProofBatch0091 ProofBatch0109 ProofBatch0098 ProofBatch0106 ProofBatch0014 ProofBatch0080 ProofBatch0108 ProofBatch0081 ProofBatch0083 ProofBatch0012 ProofBatch0004 ProofBatch0011 ProofBatch0077 ProofBatch0092 ProofBatch0079 ProofBatch0096 ProofBatch0022 ProofBatch0085 ProofBatch0062 ProofBatch0036 ProofBatch0010 ProofBatch0037 ProofBatch0031 ProofBatch0025 ProofBatch0043 ProofBatch0056 ProofBatch0055 ProofBatch0063 ProofBatch0072 ProofBatch0049 ProofBatch0028 ProofBatch0026 ProofBatch0093 ProofBatch0009 ProofBatch0044 ProofBatch0075 ProofBatch0101 ProofBatch0105 ProofBatch0103 ProofBatch0032 ProofBatch0067 ProofBatch0076 ProofBatch0038 ProofBatch0042 ProofBatch0088 ProofBatch0074 ProofBatch0040 ProofBatch0019 ProofBatch0068 ProofBatch0052 ProofBatch0064 ProofBatch0051 ProofBatch0047 ProofBatch0048 ProofBatch0100 ProofBatch0060 ProofBatch0059 ProofBatch0086 ProofBatch0087 ProofBatch0071 ProofBatch0070 ProofBatch0020 ProofBatch0078 ProofBatch0104 ProofBatch0029 ProofBatch0073 ProofBatch0030 ProofBatch0005 ProofBatch0065 ProofBatch0050 ProofBatch0041.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qz2980.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz285a Qz2252 Qz2862 Qz2316 Qz2863 Qz21c8 Qz225a Qz232e Qz2323 Qz2375 Qz21c1 Qz2251 Qz236d Qz2255 Qz2440 Qz242d Qz2322 Qz232f Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qzd62 Qz1ca3 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13ce Qz436 Qze5 Qz2bf Qz248 Qzd8a Qz473 Qz113c Qz22 Qzd57 Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qzf70 Qz1a2 Qz2075 Qz5f Qz64.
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

Lemma paid_storage input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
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
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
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
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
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

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
exact(paid_account_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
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
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz2980.

Module Qz2981.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2978 Qz23a7 Qz2063 Qz297f Qz23a5 Qz225a Qz232e Qz23a4 Qz243f Qz1f41 Qz21ae Qz27cd Qz1f55 Qzd62 Qz1ca3 Qz3 Qz436 Qz1bf Qz1c5 Qz248 Qzd8a Qz473 Qz113c Qz22 Qz1ba9 Qzd57 Qz1ad0 Qzf42 Qz17 Qz946 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz5f.
Import Qz2980 Qz28c3 Qz21c1 Qz2430 Qz1175.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma paid_capture_fields input ctxt s0 k sys lower x kb:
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
forall d op h t ret ev,
reached frame_iteration (dec_clock x) frame_dispatch_call d ->state_frame d=state_frame x ->
(op=241 \/op=242) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame d ->active_child x ev ->
evaluate(function_body(opcode_decl op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->
capture_on_switch start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old
d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:state_frame h=state_frame(dec_clock x))by exact(eq_trans HH Frame).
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
assert(active=ev)by(change(active_child x ev)in Ev;unfold active_child in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.

destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(before_mark funds_mark(function_body(opcode_decl op)),h)=(None,pre) ->placed_frame_buffer pre ev)).
{ intros pre Exec.
pose proof(paid_storage (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec I
Before After Buf Arena Fr Gap (proj1 Xs) LayoutTick Init Safe Seed Target)as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(capture_paid input ctxt s0 k lower (dec_clock x) d h t (opcode_decl op) ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(reached_trans _ _ _ _ _ _ Sys Hit) LocalHit Lt Kind Nest Xs Hp Hi _ _ Run Flow0 Pl).
intros pre r Exec Flow.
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
intros target u en Path Reach Data Args.
exact(value_rows (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap (proj1 Xs) LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qz2981.

Module Qz2982.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2978 Qz2977 Qz2857 Qz2245 Qz223c Qz2248 Qz223e Qz223d Qz3 Qz13ce Qz1b19 Qz1bf Qz46 Qz113c Qz22 Qz1c39 Qz1c3b Qz45f Qz191 Qz17 Qz946 Qz971 Qz13a3 Qz90 Qz1b00 Qz2ff Qz60f Qz7e Qz51 Qz255 Qz1a3 Qz5 Qz1d Qz96d Qz162 Qz5f.
Import Qz2973.
Import Qzd8a Qz2972.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma capture_quiet input ctxt s0 k lower (s d h t:S) f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body f)h ->reached frame_dispatch_call d(function_body f)h ->lower<=clock t ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
evaluate(function_body f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) ->
(forall pre,evaluate(started_prefix(function_body f),h)=(None,pre) ->placed_frame_buffer pre ev) ->
capture_on_switch start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre (en:S) rr,evaluate(started_prefix(function_body f),h)=(rr,pre) ->launch_flow rr ->
memory_globals pre=memory_globals en ->executing_stack_state en ev rec).
{ intros pre en rr Pre L Data.
apply(executing_stack_data pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qz1b00.owned_packet_cell s ev(ev+n2w 88)%w)as Own.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(reject_watch_seed s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Ga:forall en mid rr,reached(function_body f)h begin_generic en ->
evaluate(begin_generic,en)=(rr,mid) ->guest_arenas en).
{ intros en mid rr R Eval.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Hit R) ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f))=fst(started_parts(operand_suffix op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target started_mark [] (function_body f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f)))Qz1c39.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as(value & ->);intros Pl No cr Ct.
- destruct(checked_call_post op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A & Cur & (empty & Empty) & _).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exfalso;apply No.
refine(proj2(frozen_rejection s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre None Prefix Logic.I) _)).
exact(rejection_tail_sound h pre en mid post fin t f ev flag value Mh Prefix Data R
(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E Fail) Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
split.
2:{ pose proof(record_at_exit_run start d t mid cr _ _ _ (reached_trans _ _ _ _ _ _ LocalHit R) E (f_equal memory Eq) )as FromRun.
rewrite(f_equal globals Eq:globals t=globals mid)in Ct.
destruct(published_buffer input ctxt s0 k lower en mid ev rec D Reach (path_mapped _ _ _ _ Mh R)
Arena Fr Gap St (or_introl Q) U P (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ R HRun E)) E cr Ct)as(Origin & ReadyChild & _).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(ready_operand_data mid t child cr (f_equal (@memory_globals _) Eq) (ReadyChild child _)).
unfold active_child in ActiveChild|-*;now rewrite(f_equal globals Eq:globals t=globals mid)in ActiveChild. }
refine(capture_frame d mid t ev cr lower (f_equal (@memory_globals _) Eq) _).
refine(generic_capture input ctxt s0 k lower d en mid ev rec D Reach (reached_trans _ _ _ _ _ _ LocalHit R)
(path_mapped _ _ _ _ Mh R) Arena Fr Gap St (or_introl Q) U P _ E _ cr _).
+ exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ R HRun E)).
+ unfold placed_frame_buffer;rewrite <-(f_equal fst Data:memory pre=memory en),<-(f_equal snd Data:globals pre=globals en).
exact(Pl pre Prefix).
+ rewrite(f_equal globals Eq:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qz2982.

Module Qz2983.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2978 Qz2372 Qz2063 Qz2256 Qz2374 Qz2982 Qz224f Qz1f41 Qz21ae Qz1f55 Qzd62 Qz3 Qz436 Qz1bf Qz1c5 Qzd8a Qz473 Qz113c Qz22 Qz1ba9 Qzd57 Qz1ad0 Qz17 Qz946 Qz13a3 Qz2ff Qz60f Qz7e Qz50 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz5f.
Import Qz2980 Qz28c3 Qz21c1 Qz2430 Qz1175.
Open Scope N_scope.

Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma quiet_capture_fields input ctxt s0 k sys lower x kb:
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
forall d op h t ret ev,
reached frame_iteration (dec_clock x) frame_dispatch_call d ->state_frame d=state_frame x ->
(op=244 \/op=250) ->reached frame_dispatch_call d(function_body(opcode_decl op))h ->
state_frame h=state_frame d ->active_child x ev ->
evaluate(function_body(opcode_decl op),h)=(ret,t) ->
(exists v,ret=Some(panSem.Return v)) ->
capture_on_switch start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _) Joint TxOrder Old
d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:state_frame h=state_frame(dec_clock x))by exact(eq_trans HH Frame).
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
assert(active=ev)by(change(active_child x ev)in Ev;unfold active_child in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.

assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.

assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) ->placed_frame_buffer pre ev)).
{ intros pre Exec.
pose proof(quiet_storage_prefix (dec_clock x) bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre (opcode_decl op) None ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec I
Before After Buf Arena Mx Fr Gap (proj1 Xs) LayoutTick (ex_intro _ aa(ex_intro _ ak Linked))
(conj Ix(conj TxOrder (proj1(proj2 Old)))))as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(capture_quiet input ctxt s0 k lower (dec_clock x) d h t (opcode_decl op) ret ev rec root stack tail l hp
bs pl rows n bo arr tx log buf address msg fence first lo D U P
(reached_trans _ _ _ _ _ _ Sys Hit) LocalHit Lt Kind Nest Xs Hp Hi _ Run Flow0 Pl).
intros pre r Exec Flow.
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

Qed.
End Setup.
End Qz2983.

Module Qz2984.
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

Import Qz1b68 Qz2979 Qz297e Qz1979 Qz21b3 Qz2097 Qz2063 Qz2981 Qz1a55 Qz2983 Qz2435 Qz2430 Qz22f6 Qz1f41 Qz21ae Qz1f55 Qzd62 Qz3 Qz1b19 Qz436 Qz1c5 Qz1c6 Qzd8a Qz473 Qz113c Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz2cd Qz9ec Qz5f.
Import Qz2978 Qz946.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem bank_all_launches lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
record_launch (dec_clock x) y ->
bank_return start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Run Launch.
refine(bank_activation_dispatch start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint
Gx Read Logs Layout Arena Meter Run Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr))as Visit.
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank|-*.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Qother].
{ exact(quiet_capture_fields bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)
en (w2n b) h z r ev Site Frame Quiet Hit H (proj1 C) Body Flow). }
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Pother].
{ exact(paid_capture_fields bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) (readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)
en (w2n b) h z r ev Site Frame Value Hit H (proj1 C) Body (or_introl Flow)). }
assert(Cases:List.In(w2n b)[240;245])by(cbn[List.In]in Kind|-*;intuition congruence).
destruct Pc as(pc & ->).
assert(Cre:exists second,opcode_decl(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Cases as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second & Op).
rewrite Op in Hit,Body.
pose proof(readable_same bs tx msg fence first x (dec_clock x) eq_refl Read)as TickRead.
pose proof(storage_layout_frame _ x (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(reached_readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia) KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx))) TickRead (proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep)) ev rec tail C)as((l & X) & _).
pose proof Bank as(e & q & rest & root & stack & Live & Nest & Spill & _).
destruct C as(E & R & Chain).
pose proof(proj1 Live)as(Act & Cur & _).
unfold active_child in Act;rewrite E in Act;injection Act as <-.
rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined x ev rec _ Spill _ Chain)as Same;injection Same as <-.
pose proof(xinv_data x (dec_clock x) root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
exact(capture_creation bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(dec_clock x) h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower
D Sys Iter U P Time ltac:(lia) Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow).
Qed.
End Cleanup.
End Qz2984.

Module Qz2985.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d68 Qz11ab Qz3 Qz1 Qz1caf Qz1bf Qz473 Qz45b Qz1ca8 Qz17 Qz90 Qz10 Qz7e Qz50 Qz1919 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_active_buffer (s u:S) op:
let Q:=@active_buffered_frame HostMemory.HostMemory in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t) ->
Q u.
Proof.
intros Q M K Fetch Call Step.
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
exact(active_buffer_transfer t (set_locals(locals s)z) Fin (Step h t _ At En Hr I (fun _ _=>Fin))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
exact(buffer_dispatch_catch s z u exn Mz
(active_buffer_transfer t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))) Handler).
Qed.
End Qz2985.

Module Qz2986.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225a Qz21c1 Qz28c3 Qz2322 Qz1f41 Qz11ab Qz1c38 Qz11a8 Qz1d64 Qzd62 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qz113c Qz1c39 Qzd57 Qz45b Qz1c3b Qz45f Qzf42 Qz191 Qz17 Qz971 Qzdfe Qz2ff Qz60f Qzf54 Qz7e Qz9ff Qz50 Qz51 Qz255 Qz5 Qz1d Qz9ec Qz96d Qz5f.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma live_buffer x ev rec:Live ev rec (ev+n2w 112)%w x ->buffered_stack x ev rec.
Proof. intros (((_ & (St & _) & _) & _) & Buf & _);exact(conj St Buf). Qed.

Lemma quiet_exit_buffer input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Qr:=@active_buffered_frame HostMemory.HostMemory in
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Qr mid) ->
Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c39.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ change(active_buffered_frame(state_frame t));rewrite (One Yes).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(buffered_same_data pre en ev rec(eq_sym Data)(live_buffer pre ev rec LiveP))as Ben.
destruct(rejected_generic_buffer en mid ev rec flag (path_mapped _ _ _ _ Mh R) Fr Ben E No)as(_ & Bmid).
pose proof(buffered_same_data mid post ev rec(f_equal memory_globals Fp)Bmid)as Bpost.
pose proof(buffered_phrase Qz1c39.after_started post fin ev rec 1 _ started_tail_checked Mp Fr Bpost Tail I)as Bfin.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(buffered_same_data fin t ev rec(f_equal memory_globals Exit)Bfin).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(live_buffer t ev rec (proj1(Prefix t _ Early eq_refl))). }
pose proof(buffered_same_data pre en ev rec(eq_sym Data)(live_buffer pre ev rec (proj1(Prefix pre None Run I))))as Ben.
pose proof(buffered_throwing_generic en mid ev rec exn (path_mapped _ _ _ _ Mh R) Fr Ben E)as Bmid.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(buffered_same_data mid t ev rec(f_equal memory_globals F)Bmid).
Qed.
End Loss.
End Qz2986.

Module Qz2987.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qz1c42 Qz1140 Qz113c.
Import Qzf53 Qzecc Qzf54 Qz50 Qz51 Qzf5a Qzf5e Qzf23.
Import Qz11d3 Qz1908 Qze5f.
Theorem buffered_generic_open input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en opened child,reached begin_generic s(function_body guestFn_frame_open)en /\reached Qz1d.entry_call start(function_body guestFn_frame_open)en /\evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\frame_record child /\placed_frame_buffer opened child /\w2n child+280<=w2n ev /\
saved_table opened child 168 264 /\saved_table opened child 176 272 /\(exists childrec,scratchStart<=w2n childrec /\w2n childrec+104<=w2n child /\startup_stack opened child childrec) /\(lookup_handles opened bs pl rows n bo arr tx log builder rootmsg fence first /\linked_driver_memory opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\
exists ready endcall rv,reached begin_generic s Qz2b9.after_open ready /\state_frame ready=state_frame opened /\Qz2b9.scalar_locals ready(strlit "csnap"::Qz2b9.resume_args) /\evaluate(Qz2b9.after_open,ready)=(Some(panSem.Return rv),endcall) /\memory_globals t=memory_globals endcall /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off [144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,gas_cell ready child 112=panSem.Word cm /\w2n child+280<=w2n cm /\w2n cm+176<=dimword 64 /\(quiet_generic_arguments s ->quiet_transfer ready cm).
Proof.
intros D start Site Ev (hp & fp & sp & (Hp & Fp & Sp) & Order) Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Site (or_introl eq_refl))as(empty & Empty).
destruct(returning_generic_launch_message s t ev rec tail empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & Keep & Qmsg).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
destruct(launch_open_and_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:load_table(memory en)msg 152=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;unfold gas_cell in Addr;rewrite Addr;reflexivity. }
assert(B:load_table(memory en)msg 160=load_table(memory s)ev 176).
{ unfold load_table;rewrite Mem;unfold gas_cell in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_ & Limit & Floor & _).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(reached_domain _ _ _ _ Reach),(reached_domain _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D Reach (or_introl eq_refl))).
assert(Cont:continuation_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D Reach ltac:(cbn;auto))).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg frame Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Hend & Old & _).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before (proj1 Geo) Open)as(child & -> & Fr & End & SeparatedRanges).
destruct(older_opened_snapshots input ctxt s0 k en opened msg (n2w 1) (ValWord child) hp fp msg D Reach K M
ltac:(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto) Ord (N.le_refl _) Room CodeRoom
ltac:(intros i [->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto]) Open)
as(child2 & [= <-] & Active & (H1 & H2) & S1 & S2).
destruct(frame_open_disjoint_memory en opened ev (n2w 1) msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom (load_cell_word en msg 40) (load_cell_word en msg 48) Open)as(other & Far & [= <-] & _ & _ & Ptr & _).
destruct(frame_open_buffer en opened ev (n2w 1) msg _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split;[exact Buffer|split]]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev (n2w 1) msg fp msg _ _ Me Em Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom Open Post)as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Stack & _).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(global_word_after _ _ _ _ (strlit "evm_empty") Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal (@memory_globals _)Outer) Last)|]]]]].
split.
2:{ exists msg;split;[change(gas_cell(state_frame ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(quiet_transfer(state_frame ready)msg);rewrite AF;change(quiet_transfer opened msg).
apply(upper_quiet_transfer site opened msg (w2n msg) Room (N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(reached_domain _ _ _ _ LocalOpen),(reached_domain _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal (@memory_globals _) AF)as Frozen;change(memory_globals ready=memory_globals opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit ["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_ & Bound);rewrite(full_globals_sound key _ (preserves_key_sound key 10) _ Bound en opened _ (proj1 Me) Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do & _ & By & _).
split.
{ apply(lookup_handles_below_heap s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key [<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(opened_shared_child_memory s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End Qz2987.

Module Qz2988.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzd8a Qzeed Qzeec Qz2b9 MessageFields Qzedb Qzf0a Qzf23.
Import Qzf61.
Import Qz11f6 Qz11d3.
Import Qz113c Qz1197.
Lemma resume_buffered_indexes {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:
reached root start after_open s ->mapped s ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
placed_frame_buffer s child ->startup_stack s child rec ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
scalar_locals s(strlit "csnap"::resume_args) ->evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists en last out,reached root start(function_body guestFn_frame_start)en /\mapped en /\
placed_frame_buffer en child /\startup_stack en child rec /\(lookup_handles en bs pl rows n bo arr tx log builder msg fence first /\linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child a b) /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return out),last) /\memory_globals t=memory_globals last /\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap Buffer (Ev & Cur & Empty & Stack) Ix G Keys Run.
destruct(resume_record_frame root start s t rec ret Site M Cur Keys Run)as(en & last & out & R & Me & Gl & _ & _ & Keep & Body & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off & Size & ->);rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:startup_stack en child rec).
{ split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & sp & cap & fp & top & Base & Height & Cap & Rest);exists base,sp,cap,fp,top.
unfold gas_cell in *;rewrite !Header by lia;rewrite Gl;auto. }
assert(Buf:placed_frame_buffer en child).
{ apply(buffer_fields_transfer s en child);[now rewrite Gl| |exact Buffer].
intros i I;apply Header;unfold buffer_offset in I;lia. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact Buf|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]]].
split.
{ apply(lookup_handles_heap_words s en bs pl rows n bo arr tx log builder msg fence first Ix).
- intros;now rewrite Gl.
- now rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ Site).
- now rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site).
- intros addr Bound;apply Outside;left;lia. }
apply(opened_shared_child_memory s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold heap_ptr_at in *;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold load_table;rewrite Header by lia;reflexivity.
- unfold load_table;rewrite Header by lia;reflexivity.
Qed.
End Qz2988.

Module Qz2989.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf53 Qzf54 Qzecc.
Import Qz1c42 Qz1ce1 Qz1207 Qz11d3.
Import Qz2987 Qz2988 Qz113c Qz1197.
Theorem buffered_generic_start input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists head last out child cr,reached begin_generic s(function_body guestFn_frame_start)head /\
frame_record child /\placed_frame_buffer head child /\w2n child+280<=w2n ev /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
lookup_handles head bs pl rows n bo arr tx log builder rootmsg fence first /\linked_frame_state head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return out),last) /\memory_globals t=memory_globals last /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off [144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(quiet_generic_arguments s -> quiet_transfer head (load_table(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(buffered_generic_open input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en & opened & child & _ & _ & Open & Active & Fr & Bo & SeparatedRanges & _ & _ & (cr & Low & Gap & Stack) & (Io & Rows) & ready & endcall & rv & After & AF & Scalars & Resumed & Last & HighReady & cm & Ptr & Csep & Room & Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(linked_frame_transfer opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF (conj Stack Rows))as(St & Gr).
destruct(resume_buffered_indexes begin_generic s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap (buffer_data_transfer opened ready child (f_equal (@memory_globals _) AF) Bo) St (indexed_handles_frame opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io) Gr Scalars Resumed)as(head & last & out & R & Map & Bh & S & (Ihead & Gout) & Body & End & HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj Bh(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End) _)))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:load_table(memory head)child 112=cm).
{ unfold load_table;rewrite HighHead.
- unfold gas_cell in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(upper_quiet_transfer ready head cm (w2n child) Room ltac:(lia));[rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End Qz2989.

Module Qz298a.
Import Qz1b8c.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16ae Qz13a5 Qz124f Qz1242 Qz16c3 Qz1698 Qz1244 ShaEffect RmdEffect Qzb2d Qzb30 Qz16be Qz944 Qz945 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz16b3 Qze5 Qzee1 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17 Qz4b Qz162 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition omitted3 := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:
forallb(fun f=>standard_precompile_helper f || memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz13a5.bodyof r)(rootS3 r) f (fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_buffered input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_buffered_cell isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_buffered_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz13a5.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz298a.

Module Qz298b.
Import Qz1b8c.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a5 Qz16ae Qz1b6f Qz124f Qz1242 Qz16a2 Qz16c3 Qz1698 Qz1244 Qz16b5 Qz16b9 Qz16bb Qz16b3 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17.

Open Scope N_scope.
Local Opaque evaluate.

Local Example batch1_call_check:
forallb(fun r=>checked_activation_calls isW1
(Qz13a5.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check:
checked_activation_calls isW3
(Qz13a5.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_buffered input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_buffered_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13a5.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_buffered_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.



Theorem initialized_batch4_whole_frame_buffered input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz7e.entry_call caller b2R args(Qz13a5.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz13a5.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_buffered_cell isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz13a5.bodyof b2R)en
[] [] (proj1 Map)scratch_word(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz13a5.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_buffered_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qz298b.

Module Qz298c.
Import Qz1b8c.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ab Qz13a5 Qz124f Qz1242 Qz16c3 Qz1698 Qz1244 Qz16b5 Qz16b9 Qz16bb Qz16b3 Qze5 Qz1b73 Qz13ac Qz1247 Qz2f4 Qz1a3 Qz944 Qz945 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17 Qz39b Qzee1 Qz2b7 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:
forallb(excluded_entry byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:
forallb(fun r=>checked_activation_calls isW1 (Qz13a5.bodyof r)(rootS r)
signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_buffered input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_buffered_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13a5.bodyof r)en (rootS r)
signature_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_buffered_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qz13a5.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_buffered_store caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(excluded_body _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Qz298c.

Module Qz298d.
Import Qz1b8c.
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
Import SourceSemantics Parameters.
Import Qz1b70 Qz13a5 Qz16ae Qz124f Qz1242 Qz16a3 Qz1b78 Qz1698 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz1a3 Qz17 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition pairing_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:
forallb(fun r=>checked_activation_calls isWB
(Qz13a5.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz7e.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz7e.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> Qz7e.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_buffered input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz13a5.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz13a5.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_buffered_cell isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz13a5.bodyof r)en [] [] (proj1 Map)scratch_word(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz13a5.bodyof r)en nSB
pairing_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_buffered_cell s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qz298d.

Module Qz298e.
Import Qz1b8c.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b6e Qz4b3 Qz13a5 Qz13ab Qz16ae Qz1b6f Qz1b70 Qz298a Qz298b Qz298c Qz298d Qz1b7f Qz1b8d Qz16b3 Qz1698 Qz352 Qz2f5 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz1a3 Qz1242 Qz1247 Qz39b Qz45b Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:
forallb(fun f=>memb f dispatch_cases)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_keeps_buffered_cell input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached Qz1d.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz1d.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz1247.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_buffered input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_buffered input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_buffered input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_buffered input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_buffered input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached Qz1d.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_buffered input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
End Qz298e.

Module Qz298f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1a2 Qz466 Qz461 Qz51 Qz2ee Qz4e0 Qz1d Qz7e Qz19d Qz5 Qz3 Qz31f Qz1a3 Qz45b Qz45f Qz4b3 Qz298e Qz1b89 Qze5 Qz2f5 Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition dispatch_cell_callee f:=index_allow f ||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:invariant_check(read_only index_allow)dispatch_cell_callee prologue_dispatch=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1b8c.
Theorem initialized_prologue_dispatch_buffered input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial) prologue_dispatch mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_buffered_cell ev a ->
evaluate(prologue_dispatch,mid)=(r,last) ->launch_flow r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:preserves_phrase prologue_dispatch mid P prologue_dispatch).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(read_only_sound _ index_allow_sound p Q s t rr (path_code _ _ C _ _ At) E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=path_code _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(index_allow_sound _ Read _ _ _ _ L (set_locals ls(dec_clock s)) t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(precompile_dispatch,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:Qz7e.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
split.
* pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Cs Enter (eq_refl:leaves_active(strlit "run_precompile")=true))as B.
rewrite(run_keeps_key _ _ (proj1 active_writer_table) (_,set_locals ls(dec_clock s)) Cs B rr t Body);exact(proj1 H).
* rewrite(initialized_dispatch_keeps_buffered_cell input ctxt initial k p s args ls rt ev a rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record Floor Outside (modexp_division_frame a Floor) Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last (reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Qz298f.

Module Qz2990.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz466 Qz461 Qz51 Qz2ee Qz4e0 Qz1d Qz7e Qz19d Qz5 Qz3 Qz31f Qz1a3 Qz45b Qz45f Qz4b3 Qz298e Qz1b89 Qze5 Qz2f5 Qz352.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7f Qzecc Qzdb Qz298f.
Local Opaque guestAst.
Import Qz1b8c.
Theorem initialized_quiet_prologue_buffered input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial) prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_buffered_cell ev a ->
gas_cell en ev 112=panSem.Word msg ->quiet_transfer en msg ->
evaluate(prologue,en)=(r,t) ->finish_or_error r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(quiet_prologue_dispatch en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(prologue_domains en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(prologue_loads_message en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached Qz1d.entry_call(set_clock k initial)prologue_dispatch mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(initialized_prologue_dispatch_buffered input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End Qz2990.

Module Qz2991.
Import Qz1965.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz440 Qz9b7 Qz3 Qz4ac Qz319 Qz2f4 Qz441 Qz316 Qz43b Qz431 Qz444 Qz43a Qz17 Qz942 Qz63 Qz43c Qz2ee Qz19d Qz7e Qz5 Qzee9 Qz117c Qz1d Qz434 Qz4b.

Open Scope N_scope.

Import Qz31f.
Import Qz1221 Qz62f Qz60f Qz5f Qz1ce5 Qzef9 Qzedb Qzd8a Qz2f0 Qz2b2 Qze5 Qz46 Qz50 Qzd8b Qz2f5 Qz351 Qz1911 Qz2a3 Qz437 Qz1a3 Qzdb.
Import Qz1b24 Qz1b1c Qz1ce6 Qz2990 Qz1b8c Qzecc Qzd91 Qz843 Qz1a2.
Local Opaque evaluate guest_table guestAst.
Import Qz1197 Qz113c Qz2da.
Theorem initialized_quiet_start_buffer input ctxt s0 k head last child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) (function_body guestFn_frame_start) head ->
mapped head -> startup_stack head child rec -> frame_record child -> w2n rec+104<=w2n child ->
quiet_transfer head (load_table(memory head)child 112) ->
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
placed_frame_buffer head child ->placed_frame_buffer last child.
Proof.
intros D Root M (Ev & Cur & Em & Placed) Fr Gap Quiet Run Buf.
apply(buffer_fields_transfer head last child);[exact(unchanged_frame_pointer (function_body guestFn_frame_start) head last _ (proj1 M) eq_refl Run)| |exact Buf].
intros off Off;unfold buffer_offset in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(High:w2n child<=w2n(child+n2w off)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:handler_outside child rec (child+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn [List.In]in I.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(a:=(child+n2w off)%w)in *.
refine(proj2(startup_protected_cell head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
set(msg:=Qz843.load_table(memory head)child 112)in *.
assert(Ptr:gas_cell en child 112=panSem.Word msg).
{ change(gas_cell(state_frame en)child 112=panSem.Word msg);rewrite Frame;exact(Qzd91.load_cell_word head child 112). }
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);now rewrite Frame).
refine(initialized_quiet_prologue_buffered input ctxt s0 k en child msg a r t D
(reached_trans _ _ _ _ _ _ Root Site) Active Fr _ _ Ptr Q Body Flow).
* exact(N.le_trans _ _ _ (proj1 Fr) High).
* right;exists off;auto.
Qed.
End Qz2991.

Module Qz2992.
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
Import alignment.
Import Parameters.
Import Qz1a44 Qz2985 Qz2245 Qz25ef Qz2100 Qz2986 Qz2430 Qz1f41 Qz11ab Qz2989 Qz11a8 Qzd62 Qz3 Qz2b0 Qz13ce Qz436 Qz1bf Qzdf8 Qzd8a Qz473 Qz1ba9 Qzd57 Qz2991 Qz1ce7 Qz1ad0 Qzf1e Qz11da Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz2e4 Qz7e Qz9ff Qz1a3 Qz5 Qz1d Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_dispatch_buffer op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
active_buffered_frame t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _) Layout.
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_active_buffer s t op
Ms ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_exit_buffer s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) _).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre (value & Result) ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Ar:child_arena en rec).
{ destruct Aen as(hp0 & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Fit & _).
pose proof(proj1(proj2 St))as(base & cap & top0 & _ & _ & T & Bound & _).
rewrite Sp in T;injection T as <-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))). }
assert(Geo:separated_records ev rec [])by(split;[exact Fr|split;[exact Sep|intros word0 I0;inversion I0]]).
destruct(buffered_generic_start input ctxt s0 k en mid ev rec [] bs pl rows n bo arr tx log builder msg fence first a b
D Here (proj1(proj1 St)) Aen Ar Geo
(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre (eq_sym Data) Dom Byte)
(linked_driver_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Data) Dom Byte New) Launch)
as(entry & last & out & c & cr & Start & Fc & Placed & _ & _ & Gap & _ & (Sc & _) & Body & Back & _ & Quiet).
pose proof(path_mapped _ _ _ _ Men Start)as Me.
pose proof(reached_trans _ _ _ _ _ _ Here Start)as Src.
pose proof(initialized_quiet_start_stack input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap (Quiet Args) Body)as NewStack.
pose proof(initialized_quiet_start_buffer input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap (Quiet Args) Body Placed)as NewBuf.
exists c,cr;exact(conj Fc(conj Gap(buffered_same_data last mid c cr Back(conj NewStack NewBuf)))).
Qed.
End Qz2992.

Module Qz2993.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23c9 Qz1c37 Qz11a8 Qz3 Qz95d Qz1 Qze5 Qz1c32 Qz1c13 Qz1ca9 Qz1ca5 Qz1f26 Qz17 Qz3c Qz1b Qz484 Qz5 Qz8c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Section Rejection.
Context {F:Type}(ev rec:word 64).
Local Abbreviation W:=(fun x:state 64 F=>buffered_stack x ev rec).
Hypothesis Fr:frame_record ev.
Lemma clear_empty_buffer (x z:state 64 F):
mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(Q)as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qz8c.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(ordinary_call_exit _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
refine(buffered_refund_fields x (set_locals(locals x)u) ev rec Fr G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
Qed.

Lemma funds_reject_buffer (s t:state 64 F) p:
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
pose proof(buffered_phrase cr_push s m1 ev rec 1 None Ck M Fr Q Push Logic.I)as Q1.
pose proof(mapped_preserved _ _ _ _ Push M)as M1.
destruct(normal_decl _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(seq_done _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(clear_empty_buffer d m2 M1(buffered_same_data m1 d ev rec eq_refl Q1)Rc)as Q2.
pose proof(mapped_preserved _ _ _ _ Rc M1)as M2.
destruct(seq_done _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(buffered_refund_store m2 m3 ev rec _ _ W1 Fr Q2 St1)as Q3.
refine(buffered_same_data u (leave_local m1 u(strlit "empty")) ev rec eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(buffered_refund_store m3 u ev rec _ _ W2 Fr Q3 Rest2).
- destruct(seq_done _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S2 in St2.
pose proof(buffered_refund_store m3 m4 ev rec _ _ W2 Fr Q3 St2)as Q4.
exact(buffered_optional_refund m4 u ev rec
(mapped_preserved _ _ _ _ St2(mapped_preserved _ _ _ _ St1 M2)) Fr Q4 IfR).
Qed.

Lemma funds_throw_buffer (s t:state 64 F) p ex:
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
- exact(buffered_phrase cr_push s t ev rec 1 _ (proj1 cr_checks) M Fr Q Push eq_refl).
Qed.
End Rejection.
End Qz2993.

Module Qz2994.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz23ca Qz2993 Qz1f44 Qz1c38 Qz11a8 Qz1d64 Qz1ca3 Qz3 Qz1 Qze5 Qz1c39 Qz1c13 Qz1ca9 Qz1ca5 Qz1ca6 Qz45f Qz17 Qz90 Qz2ff Qz7e Qz50 Qz51 Qz5 Qz96d Qz5f Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Funds.
Context (f:decl 64) (h u last t:S) (ev:word 64).
Local Abbreviation body:=(function_body f).
Context (rec:word 64).
Hypotheses (M:mapped h) (Exit:state_frame t=state_frame last)
(Fr:frame_record ev) (Bu:buffered_stack u ev rec) (Bad:~buffered_stack t ev rec).
Lemma buffer_paid m r pay:
(pay=cc_pay \/pay=call_pay) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(Qz1c39.after_started,m)=(r,last) ->
launch_flow r ->funds_launch f h u t ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h begin_generic en /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en).
{ exact(paid_run _ _ _ _ _ Pay (proj1 Mu)Site Run). }
destruct C as(en & flag & mid & Reach & En & Gen & Frame & Started & Addresses).
pose proof(buffered_same_data u en ev rec En Bu)as Ben.
pose proof(proj1(proj1 Ben))as A.
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:has_word m(strlit "started")(n2w 1))by exact Started.
destruct(started_tail_return _ _ _ Key Tail)as(value & ->).
pose proof(Qz1c39.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj (eq_trans Exit Frame) Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(rejected_generic_buffer en mid ev rec flag Me Fr Ben Gen Fail)as(_ & Bmid).
exact(buffered_same_data last t ev rec (f_equal memory_globals Exit)
(buffered_phrase Qz1c39.after_started m last ev rec 1 r started_tail_checked
(mapped_preserved _ _ _ _ Run Mu) Fr (buffered_same_data mid m ev rec(f_equal memory_globals Frame) Bmid) Tail Flow)).
Qed.
Lemma buffer_paid_throw pay ex:
(pay=cc_pay \/pay=call_pay) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h begin_generic en ->guest_arenas en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h begin_generic en /\memory_globals en=memory_globals u /\
evaluate(begin_generic,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\state_frame last=state_frame mid).
{ destruct Pay as[->| ->];[exact(cc_pay_throw _ _ _ _ ex(proj1 Mu)Site Run)|exact(call_pay_throw _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en & mid & R & En & Gen & Frame).
apply Bad;exact(buffered_same_data mid t ev rec(f_equal memory_globals(eq_trans Exit Frame))
(buffered_throwing_generic en mid ev rec ex (path_mapped _ _ _ _ M R) Fr
(buffered_same_data u en ev rec En Bu) Gen)).
Qed.
Lemma buffer_suffix reject pay r:
(reject=cc_reject \/reject=call_reject) ->(pay=cc_pay \/pay=call_pay) ->
let test:=If check_funds reject pay in
falls_through test=true ->reached body h (Seq test Qz1c39.after_started)u ->
evaluate(Seq test Qz1c39.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h begin_generic en ->guest_arenas en) ->funds_launch f h u t ev r.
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
+ exfalso;apply Bad;exact(buffered_same_data last t ev rec(f_equal memory_globals Exit)
(buffered_phrase Qz1c39.after_started m last ev rec 1 r started_tail_checked
(mapped_preserved _ _ _ _ Test Mu) Fr (funds_reject_buffer ev rec Fr u m reject Reject Mu Bu Test) Tail Fl)).
+ exact(buffer_paid m r pay Pay Mu Reach Test Tail Fl).
- pose proof(falls_through_sound test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(buffered_same_data last t ev rec(f_equal memory_globals Exit)
(funds_throw_buffer ev rec Fr u last reject ex Reject Mu Bu Test)).
+ exfalso;exact(buffer_paid_throw pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
End Qz2994.

Module Qz2995.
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
Import Qz2994 Qz23c8 Qz23ca Qz2245 Qz21b3 Qz28d1 Qz1f44 Qz28d8 Qz225a Qz21c1 Qz1a55 Qz2986 Qz242d Qz2322 Qz1f41 Qz11ab Qz11a8 Qzd62 Qz1ca3 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qz248 Qzd8a Qz473 Qz113c Qzd57 Qz45b Qz1ca9 Qz1ca5 Qz1ca6 Qz45f Qzf42 Qz191 Qz17 Qzdfe Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz1830 Qz5f.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_exit_buffer head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->active_buffered_frame mid) ->
active_buffered_frame t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre /\operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(paid_catalog s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L & Q).
exists ev,rec;exact(conj Fr(conj Gap(live_buffer s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec LiveP))). }
destruct(Prefix pre None Run I)as(LiveP & Record & L & Q).
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(buffered_stack t ev rec))as[Tail|No].
{ exists ev,rec;auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
pose proof(reached_return_time _ _ _ _ A)as T.
destruct(evaluate(begin_generic,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Launch:funds_launch f0 h u t ev r).
{ pose proof(buffered_same_data pre u ev rec(eq_sym Data)(live_buffer s bs pl rows n bo arr tx log buf address msg fence first lo pre ev rec LiveP))as Bu.
destruct Kind as[E|E];rewrite E in Arenas.
- rewrite E in Cut,At;destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No call_reject call_pay r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Shape Arenas).
- rewrite E in Cut,At;destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No cc_reject cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Shape Arenas). }
destruct Launch as(en & mid & val & Eq & Reach & Act & E & Call & Back & Args).
exact(active_buffer_transfer mid t Back
(Push pre u en mid val Run (ex_intro _ target Path) Data Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qz2995.

Module Qz2996.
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
Import Qz238c Qz2388 Qz239b Qz243b Qz243d Qz239a Qzdb Qz3 Qz2a5 Qz13ce Qzd91 Qz150 Qz46 Qz1140 Qz2b2 Qze5 Qz13af Qzdf8 Qz2e3 Qzd8a Qz113c Qz4aa Qz17 Qz13a3 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz1c3f Qz7e Qz50 Qz51 Qz4b7 Qzeba Qz5 Qz1197 Qz1c4b Qz96d Qz162 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition paid_buffer_entry (s t:S) (rec:word 64):Prop:=
exists entry final child cr msg out,
reached begin_generic s(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
placed_frame_buffer entry child /\
gas_cell entry child 112=panSem.Word msg /\readable_start_mode entry child cr msg.

Theorem paid_buffer_entry_at (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode false s t ev rec ->
readable_launch_rows s ->
paid_buffer_entry s t rec.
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
destruct(frame_open_buffer en opened ev (n2w 1) msg _ Me
(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Ee Cont K M Open)as(c & _ & Ec & _ & B).
rewrite Act in Ec;injection Ec as <-.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj _(conj Ptr Q)))))))))).
refine(buffer_fields_transfer opened entry child _ _ B).
- now rewrite Gentry.
- intros i I;unfold gas_cell;apply Above.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold buffer_offset in I;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma paid_buffer_opening (pre en mid:S) ev rec tail root stack:
mapped en ->guest_arenas en ->memory_globals en=memory_globals pre ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state pre ev rec ->
current_chain pre ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
log_between pre ev rec ->readable_launch_rows en ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
paid_buffer_entry en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(executing_stack_data pre en ev rec Data Stack)as St.
assert(L:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite (f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (f_equal fst Data) (proj2(proj2 Chain))))). }
exact(paid_buffer_entry_at en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(reached_message_site_mode false en mid ev rec (proj1 M) Arena Fr Sep St L Logic.I Gen) Rows).
Qed.
End Qz2996.

Module Qz2997.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz27a4 Qz243d Qzdb Qz3 Qz2da Qz46 Qz2b2 Qz351 Qze5 Qzd8a Qz113c Qz17 Qz2ff Qz60f Qz7e Qz5 Qz1d Qz1197.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem paid_start_buffer input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
gas_cell s ev 112=panSem.Word msg ->readable_start_mode s ev rec msg ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
placed_frame_buffer s ev ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\placed_frame_buffer t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run B.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(paid_start_debit input ctxt s0 k lower s t ev rec ret msg D M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run)
as(A & C & _ & Keep).
refine(conj A(conj C(buffer_fields_transfer s t ev
(unchanged_frame_pointer (function_body guestFn_frame_start) s t _ (proj1 Ms) eq_refl Run) _ B))).
intros off Off;unfold buffer_offset in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(High:w2n ev<=w2n(ev+n2w off)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:handler_outside ev rec (ev+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn [List.In]in I.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Keep (ev+n2w off)%w ltac:(lia) (or_intror High) (or_intror(ex_intro _ off(conj Off eq_refl))) Away).
Qed.
End Qz2997.

Module Qz2998.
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
Import Qz239c Qz1a44 Qz2985 Qz2245 Qz25ef Qz2100 Qz21b3 Qz2388 Qz23a7 Qz210f Qz2995 Qz23a5 Qz2996 Qz225a Qz232e Qz2997 Qz21c1 Qz23a4 Qz1a55 Qz28b7 Qz2432 Qz243b Qz2430 Qz243f Qz28c5 Qz2248 Qz1f41 Qz2398 Qz1f42 Qz11ab Qzd62 Qz3 Qz13ce Qz436 Qz1bf Qz2e3 Qzd8a Qz473 Qz1ba9 Qzd57 Qz2f0 Qz1ad0 Qz45f Qzf42 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qzef9 Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz1197 Qz9ec Qz1830 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_dispatch_buffer cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists e c,startup_stack t e c) ->active_buffered_frame t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_active_buffer s t op
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(paid_exit_buffer s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Root Path) PL ltac:(lia) ltac:(lia) BA FB Gs Good _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact E).
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(readable_sender s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(paid_accounts_only s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(reduce_paid_price s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

pose proof(paid_context_joint s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ AtEn))as Clock.
assert(Aen:guest_arenas en).
{ refine(generic_arenas input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(executing_stack_data pre en ev rec Same Stack)as St.
pose proof(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X)))))as Log.

assert(PreChain:current_chain pre ev rec tail).
{ exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions (proj1 IxPre) OrderPre MarkPre)as(Tables & Journal).
pose proof(located_readable_current_key s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres)as Input.
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(readable_input_rows h pre u ev (opcode_decl op) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
destruct(paid_buffer_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)
as(entry & final & child & cr & cm & out & SiteF & Body & Back & Ev & Cur & Fc & LowC & GapC & PlacedC & Ptr & Mode).
pose proof(reached_trans _ _ _ _ _ _ Here SiteF)as RootF.
destruct(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D RootF (or_introl eq_refl))as(empty & Empty).
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ SiteF))as TimeF.
rewrite Body in TimeF;cbn[snd]in TimeF.
destruct(paid_start_buffer input ctxt s0 k lower entry final child cr out cm D M RootF (ex_intro _ empty Empty)
Ev Cur Fc GapC LowC Ptr Mode U P TimeF Body PlacedC)as(V & C0 & B).
destruct Post as(e & c & S0).
pose proof(startup_stack_frame_eq t mid e c (eq_sym(eq_trans(End value Ret)Out)) S0)as S1.
pose proof S1 as(A1 & C1 & _).
unfold active_child in V,A1;rewrite (f_equal snd Back:globals mid=globals final),V in A1;injection A1 as <-.
rewrite (f_equal snd Back:globals mid=globals final),C0 in C1;injection C1 as <-.
exists child,cr;exact(conj Fc(conj GapC(conj S1(buffer_data_transfer final mid child Back B)))).
Qed.
End Qz2998.

Module Qz2999.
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
Import Qz21c5 Qz20b5 Qz2327 Qz2324 Qz235d Qz28e4 Qz28e5 Qz28e6 Qz1a44 Qz28e7 Qz21b3 Qz2316 Qz20fe Qz225a Qz21c1 Qz235f Qz2447 Qz2430 Qz2322 Qz1f41 Qz21ae Qz2387 Qz1843 Qzd62 Qz3 Qz1cad Qz13ce Qz436 Qz1bf Qz2b2 Qze5 Qzd8a Qz473 Qz1ba9 Qzd57 Qz45b Qz1ad0 Qz1cab Qzf42 Qz191 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz64.
Import Qz242d.
Import Qz2388 Qz13a3 Qz2e3.
Import Qz45f Qz1a55 Qz1a6b Qz2908 Qz2909 Qz1830.
Import Qz2100 Qz25ef.
Import Qz2068 Qz28c5 Qz28b9.
Import Qz11ab Qz11a8 Qz2986 Qz2985 Qz113c Qz1197.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_buffer_case (head:S) cell dir floor packet stop (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
active_buffered_frame y.

Theorem creation_dispatch_buffer cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
input_nibble_order start pl ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
creation_buffer_case head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
active_buffered_frame t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_active_buffer s t op
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->launch_flow result ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(creation_catalog_prefix s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root Path) PL FL O BA FB Gs). }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & _).
pose proof(paid_context_joint s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
pose proof(paid_context_joint s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
apply(active_buffer_transfer pre y Y);exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz2999.

Module Qz299a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz21c5 Qz232c Qz232b Qz235d Qzdff Qz1cad Qz1c39 Qz45f Qzed6 Qz50.
Import Qz2a0 Qz21c4 Qz23f4 Qz259b Qz23ef Qz1d6f Qz21c6 Qz223e Qzdb Qz253 Qz4d Qz4c Qz2bf Qz7f Qz1c35 Qz17 Qz944 Qzed4 Qz47f Qz5 Qz1c3c Qz64.
Import Qz259d Qz11a8 Qz1c37 Qz11ab Qz1197.
Import Qz2b2 Qz51 Qze5 Qzd8a Qz46 Qzef9 Qz1c32.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition buffer_tail (s t:S) ev:=forall rec,frame_record ev ->buffered_stack s ev rec ->buffered_stack t ev rec.
Lemma buffer_frame (s t:S) ev:state_frame t=state_frame s ->buffer_tail s t ev.
Proof. intros Eq rec _;exact(buffered_same_data s t ev rec(f_equal memory_globals Eq)). Qed.
Lemma buffer_join (s t u:S) ev:buffer_tail s t ev ->buffer_tail t u ev ->buffer_tail s u ev.
Proof. intros A B rec Fr H;exact(B rec Fr(A rec Fr H)). Qed.
Lemma buffer_stack (s t:S) ev stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->buffer_tail s t ev.
Proof.
intros Check M Run Flow rec Fr Live;exact(buffered_phrase stmt s t ev rec fuel r Check M Fr Live Run Flow).
Qed.

Lemma insufficient_buffer (s t:S) ev r:
mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) ->buffer_tail s t ev \/creation_warming s t r.
Proof.
intros M Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs s);exact M).
assert(Check:checked_effects(effect_function stack_effect 1)gc_rej1=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
exact(buffer_join s u t ev(buffer_frame _ _ _ Eq)
(buffer_join u last t ev(buffer_stack _ _ ev _ 1 _ Check Mu Rej Fl)
(buffer_frame _ _ _ Exit))).
Qed.

Lemma creation_buffer_exit (u en mid t post last:S) ev r:
mapped en ->launch_flow r ->
creation_outcome u en mid t r ->state_frame mid=state_frame last ->
buffer_tail post last ev ->buffer_tail post t ev.
Proof.
intros M Flow [(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)] E A.
- exact(buffer_join post last t ev A(buffer_frame _ _ _ (eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Run M).
exact(buffer_join post last t ev A(buffer_join last v t ev(buffer_frame last v ev E)
(buffer_join v w t ev(buffer_stack _ _ ev _ 1 _ started_tail_checked Mv Tail Flow)
(buffer_frame _ _ _ Exit)))).
Qed.
Local Example collision_shape:nonce_tail true=
Seq(refund_slot 184 "create_gas")(Seq refund_if_charged reject_push_tail).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.


Lemma collision_buffer_store (s t:S) ev:
evaluate(refund_slot 184 "create_gas",s)=(None,t) ->buffer_tail s t ev.
Proof.
intros Run rec Fr X.
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
pose proof Run as E;unfold refund_slot in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s (Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word [184] (gas_addr(strlit "ev")184)
(Op asm.Add[gas_load(strlit "ev")184;Var Local(strlit "create_gas")]) s ev ptr v eq_refl Ev A V)
as(i & scalar & [<-|[]] & -> & ->).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)))as Keep.

destruct X as((V0 & C & B0 & Stack) & Ix).
assert(Cells:forall j,List.In j [8;16;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Keep;intro Eq;apply offset_equal in Eq;cbn[List.In]in J;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(buffer_fields_transfer s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold gas_cell;apply Keep;intro Eq;apply offset_equal in Eq;
unfold buffer_offset in J;change(dimword 64)with 18446744073709551616 in *;intuition lia.
Qed.
Theorem collision_buffer (s t:S) ev r:
mapped s ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->buffer_tail s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(refund_slot 184 "create_gas",s)=(None,u) /\
evaluate(refund_if_charged,u)=(None,v) /\evaluate(reject_push_tail,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(returning_sequence (refund_slot 184 "create_gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(quiet_before_throw (refund_slot 184 "create_gas") _ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw _ _ u t ex(proj1(mapped_preserved _ _ _ _ A M)) credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(mapped_preserved _ _ _ _ A M)as Mu.

refine(buffer_join s u t ev(collision_buffer_store _ _ ev A)(buffer_join u v t ev _ _)).
- intros rec Fr X;exact(buffered_optional_refund u v ev rec Mu Fr X B).
- refine(buffer_stack v t ev _ 2 _ reject_push_effect(mapped_preserved _ _ _ _ B Mu) C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qz299a.

Module Qz299b.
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
Import Qz2344 Qz2342 Qz232b Qz28df Qz2343 Qz2318 Qz225a Qz25f2 Qz21c6 Qz1f41 Qzd62 Qzdb Qz1 Qze5 Qz1c32 Qzd57 Qz17 Qzed4 Qz2ff Qz7e Qz50 Qz1a3 Qzf0b Qz5.
Import Qz2331 Qz1a55 Qz290e Qz28e0 Qz28c4.
Import Qz223e Qz259b.
Import Qz1c37 Qz290f Qz299a.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem reach_deploy_buffer start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\buffer_tail v last ev) \/
catalog_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & Lv & Cv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
split;[exact L|].
refine(buffer_join v final last ev _ (buffer_frame _ _ _ Exit)).
intros c F0 S0;refine(buffered_refund_fields v final ev c F0 G D B _ S0).
intros x Free;apply W;intros j J;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path v u ev Fr Move) Lv)as StoredU.
assert(Cu:Cat u).
{ exact(refund_catalog head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(path_mapped _ _ _ _ M At) Cv (gas_refund_path v u ev Fr Move) ltac:(now rewrite(proj1 Move))). }
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End)))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz299b.

Module Qz299c.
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
Import Qz21e4 Qz239f Qz232b Qz28e9 Qz2565 Qz2566 Qz2437 Qz23ef Qz28eb Qz28ec Qz1d6f Qz225a Qz244e Qz242d Qz1a59 Qz1f41 Qz21ae Qzd62 Qzdb Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1181 Qz1d Qz9ec.
Import Qz1a55 Qz1a6b Qz2913 Qz2914 Qz271f Qz1830.
Import Qz2068 Qz2915.
Import Qz1cb1 Qz23fb Qz113c Qz843.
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

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition buffer_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,placed_frame_buffer after ev /\Cat after /\ read_head bs pl rows n bo arr tx log builder msg fence first after /\
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_buffer_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
catalog_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
exists hit,buffer_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Ce & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End) L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(catalog_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia) BA ltac:(lia) FB SP Nib OriginHead Ce)
as(u & t & v & Cu & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t /\replay_extension u t bs tx msg).
{ refine(transfer_commit_replay input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v
D M0 (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)) Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_ & _ & items & _ & _ & _ & _ & _ & _ & (prior & (rn & State) & Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct & Reads).
exists hit,u,after,stop,addr;split.
{ destruct(proj1(proj2 Lu))as(ptr & Name & Base & Len & Fit).
exists ptr;split.
- rewrite(f_equal globals E:globals after=globals t).
rewrite(creation_writer_keys u t guestFn_modify_state_commit v (proj1(path_mapped _ _ _ _ M At)) (or_intror(or_intror eq_refl)) Edit
(strlit "frame_mem_ptr") ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(KeepFields:forall i,i<=40 ->load_table(memory after)ev i=load_table(memory u)ev i).
{ intros i Small;unfold load_table;rewrite(f_equal memory E:memory after=memory t),High;[reflexivity|].
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !KeepFields by lia;exact(conj Base(conj Len Fit)). }
split.
{ exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(read_frame bs pl rows n bo arr tx log builder msg fence first t after E
(nonce_rejoin s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High (proj1(proj1(proj2 Ct))) Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1d6f.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qz299c.

Module Qz299d.
Import Qz9e3 Qz891.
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
Import alignment.
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz235d Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz2388 Qz23ef Qz28ed Qz244d Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qzd57 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz2db.
Import Qz1a55 Qz2904 Qz290a Qz290b Qz290c Qz290e Qz290f Qz2911 Qz2912 Qz2913 Qz2916 Qz28c4 Qz2f5 Qz13e7 Qz13e5 Qz1830.
Import Qz2068 Qz2915 Qz28c6 Qz259b Qz259d Qz2917.
Import Qz11ab Qz11a8 Qz2986 Qz2985 Qz113c Qz1197.
Import Qz2999 Qz299b Qz299a Qz299c.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_open_buffer_case (head:S) cell dir floor packet limit (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
placed_frame_buffer after ev ->Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first after ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
active_buffered_frame y.

Theorem creation_buffer_warm head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->creation_open_buffer_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_buffer_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold creation_buffer_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit) Gpre.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
pose proof(creation_sender_catalog s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_buffer _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((creation_buffer_exit u en mid y _ last ev r Me F Out Exit Reject) rec Fr (live_buffer s bs pl rows n bo arr tx log buf address msg fence first lo _ ev rec LivePost)).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(reach_alive_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(reach_warm_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm ltac:(lia) ltac:(lia) Gpost) PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Alive.
destruct(reach_deploy_buffer s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & TailR)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((creation_buffer_exit u en mid y v last ev r Me F Out Exit TailR) rec Fr (live_buffer s bs pl rows n bo arr tx log buf address msg fence first lo v ev rec Lv)). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(reach_checks_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Checks.
pose proof(reach_collision_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia) BA ltac:(lia) FB SP Nib OriginHead)as Collision.
pose proof(reach_nonce_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(reach_buffer_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)
as(hit & entry & after & stop & sender & Ba & Gaft & ReadA & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
exact(
(creation_buffer_exit u en mid y after last ev r Me F Out Exit
(buffer_join after stop last ev (collision_buffer after stop ev o Ma Flow RunA)
(buffer_frame _ _ _ Final))) rec Fr (conj(proj1 St) Ba)). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Ba Stored Step ReadA Gaft).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qz299d.

Module Qz299e.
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
Import Parameters SourceSemantics.
Import extra.
Import Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2437 Qz21ae Qz2b9 Qzdf8 Qz1cb1 Qzf5b Qz9ff Qz51 Qz1a51 Qz1d6a Qz1c8.
Import Qz28fe Qz2903 Qz1a55 Qz1a6b Qz1830.
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz235d Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz2388 Qz23ef Qz28ed Qz244d Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qzd57 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz2db.
Import Qz2068 Qz2918 Qz2878 Qz210f Qzef9.
Import Qz11ab Qz11a8 Qz2986 Qz2985 Qz113c Qz1197.
Import Qz299d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_buffer_case (head:S) cell dir floor packet stop (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
gas_cell z m 152=gas_cell z ev 168 ->gas_cell z m 160=gas_cell z ev 176 ->
(exists e c,startup_stack last e c) ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
active_buffered_frame last.

Theorem creation_open_buffer head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
(exists e c,startup_stack t e c) ->
creation_launch_buffer_case head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_buffer_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold creation_open_buffer_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain PlacedA Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(guard_catalog head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec
Ra (proj1(proj1 Stack)) (proj1 Tz) Ready Fr Lo Gap Hi (proj1(proj1(proj2 Gz))) Replay)as Rz.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
apply(active_buffer_transfer z y E).
exists ev,rec;refine(conj Fr(conj Gap(conj (proj1 Ready) _))).
refine(buffer_fields_transfer a z ev _ _ PlacedA).
- rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros i I;unfold gas_cell;apply Hi;unfold buffer_offset in I.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(active_buffer_transfer last y (eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold gas_cell;rewrite (Hi (ev+n2w 168)%w) by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold gas_cell;rewrite (Hi (ev+n2w 176)%w) by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];[|congruence].
destruct Post as(e & c & S0).
exists e,c;exact(startup_stack_frame_eq t last e c (eq_sym(eq_trans (End w Ret)(eq_trans Back Exit))) S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz299e.

Module Qz299f.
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
Import Qz239f Qz2621 Qz2622 Qz241d Qz28ef Qz241e Qz241f Qz241c Qz2566 Qz21b1 Qz21b3 Qz20fd Qz260e Qz2451 Qz1a59 Qz25d4 Qz260d Qz2157 Qz2f5 Qzdc8 Qz1911 Qz50 Qz162 Qz5f.
Import Qz22b1 Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2565 Qz2437 Qz2388 Qz242d Qz1f41 Qz21ae Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz2e3 Qz1cb1 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qzf5b Qz7e Qz9ff Qz51 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz1c8.
Import Qz22 Qz28f0 Qz1a55 Qz28b7 Qz28fd Qz1830 Qz13e8 Qz13e7.
Import Qz2919 Qz291a Qz2878 Qz291b Qz28db Qz28cb Qz27a4 Qz243d Qz1a6b Qz270b Qz11fa Qzd8a Qz1c4a Qzd91 Qz843 Qz2f0.
Import Qz11ab Qz11a8 Qz2986 Qz2985 Qz113c Qz1197.
Import Qz299e Qz1140 Qz2997.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst guest_table.
Theorem creation_launch_buffer head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->input_floor_before boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_launch_buffer_case head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _) L0 PL Out BA FL Nib Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_buffer_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior) AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Root (or_introl eq_refl))as Emp.
destruct(frame_open_buffer op opened ev (n2w 2) m _ Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(rewrite Ge;exact Ez) ltac:(exists rec;rewrite Ge;exact Cz) Tag Msg Open)as(ch & [= <-] & _ & _ & B).
assert(Bentry:placed_frame_buffer entry child).
{ refine(buffer_fields_transfer opened entry child _ _ B).
- now rewrite G.
- intros i I;unfold gas_cell;apply Other;intros(j & SmallJ & OffEq);apply(f_equal w2n)in OffEq.
destruct Fc as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold buffer_offset in I;rewrite !frame_slot_offset in OffEq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(paid_start_buffer input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call Bentry)
as(Ef & Cf & Bfinal).
destruct Post as(e & c & S0).
pose proof S0 as(A1 & C1 & _).
unfold active_child in Ef,A1;rewrite (f_equal snd End:globals last=globals final),Ef in A1;injection A1 as <-.
rewrite (f_equal snd End:globals last=globals final),Cf in C1;injection C1 as <-.
exists child,cr;exact(conj Fc(conj Gap(conj S0(buffer_data_transfer final last child End Bfinal)))).
Qed.
End Qz299f.

Module Qz29a0.
Import Qzea5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz20b5 Qz1a44 Qz2100 Qz20fe Qz1a55 Qz28b7 Qz2992 Qz2430 Qz22f6 Qz1f41 Qz21ae Qz11ab Qz3 Qz437 Qz436 Qz1bf Qz1c5 Qz1c6 Qz1c2 Qzd8a Qz113c Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz2c4 Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz7f Qz50.
Import Qz2998 Qz21b4 Qz21b3 Qz210f Qz1f55 Qz1b68 Qz1a6b.
Import Qz299f Qz299e Qz299d Qz2999 Qz1911.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).

Lemma launch_boundary_buffer input ctxt s0 k lower sys cut x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
storage_key_order bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->input_floor_before start pl ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->past_meter head cut ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
banked_launch_head start y ->
record_launch (dec_clock x)y ->
forall e,active_child y e ->placed_frame_buffer y e.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Bank
(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End).
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:layout_funding start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)as J.
pose proof(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n sponge_frontier<=w2n bs)by lia.
enough(Live:active_buffered_frame u).
{ destruct(active_buffer_transfer u y End Live)as(c & rec0 & _ & _ & ((E & _) & Buf)).
intros e A;unfold active_child in E,A;rewrite E in A;injection A as <-;exact Buf. }
refine(creation_dispatch_buffer cell dir floor packet stop (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
L H SP PL ltac:(lia) ltac:(lia) BA Bo Nib
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) _).
refine(creation_buffer_warm head cell dir floor packet stop (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) SP Bo _).
refine(creation_open_buffer head cell dir floor packet stop (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) SP Bo
(ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y u ev rec (eq_sym End) St))) _).
refine(creation_launch_buffer head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib Input Pl Bo).
destruct J as(_ & (c & r & a & d & Fr & Lo & Gap & Stack & _) & _).
exists c,r;auto. }
2:{
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(paid_dispatch_buffer cell dir floor packet stop (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap Paid Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)
SP eq_refl PL O BA Low Nib Input Pl Bo
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)
(ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y u ev rec (eq_sym End) St))))as New.
destruct(active_buffer_transfer u y End New)as(c & rec0 & _ & _ & ((E & _) & Buf)).
intros e A;unfold active_child in E,A;rewrite E in A;injection A as <-;exact Buf. }
pose proof(active_buffer_transfer u y End (quiet_dispatch_buffer (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap Quiet Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)))as(c & rec & _ & _ & ((E & _) & Buf)).
intros e A;unfold active_child in E,A;rewrite E in A;injection A as <-;exact Buf.
Qed.
End Switch.
End Qz29a0.

Module Qz29a1.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz1b12 Qz1b68 Qz2737 Qz21b6 Qz2830 Qz284c Qzdb Qz13cd Qz1b09 Qz2e3 Qzd8a Qz1c9b Qz13a3 Qz1b10 Qz1c40 Qz1c99 Qz1b90 Qz2cd Qz2db.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Import Qz44b Qz44e Qz13ce Qz1b67 Qz46 Qz13d2.

Import Qze5 Qz2972 Qz1b69 Qz17 Qz1d Qz60f Qz865 Qz13be.

Lemma launched_execution (start t:S) lower child rec:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
frame_record child ->w2n rec+104<=w2n child ->
launched_record start t rec ->ready_operand_bank t child rec ->
executing_stack_state t child rec.
Proof.
intros M Base U P Cut Fr Gap Origin (Stack & Bank & _).
split;[exact Stack|split;[exact Bank|]].
destruct Stack as(E & R & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Floor & Fit & _).
destruct Bank as(b & n & old & _ & _ & Old & Bound & _).
rewrite T in Old;injection Old as <-.
exists child,rec;split;[exact E|split;[exact R|split;[exact Fr|split;[lia|split;[exact Gap|right]]]]].
destruct(narrow_pair_history Qz1d.entry_call start lower (lower+1) ltac:(lia) U P)as(U1 & P1).
exact(executing_launch_words start t lower rec M Base U1 P1 Cut Origin).
Qed.
End Qz29a1.

Module Qz29a2.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz1b12 Qz1b68 Qz2737 Qz21b6 Qz2830 Qz284c Qzdb Qz13cd Qz1b09 Qz2e3 Qzd8a Qz1c9b Qz13a3 Qz1b10 Qz1c40 Qz1c99 Qz1b90 Qz2cd Qz2db.
Import Qz2972 Qz29a1 Qz1d Qz60f Qz17.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Import Qz44b Qz44e Qz13ce Qz1b67 Qz46 Qz13d2.

Lemma launch_bank_step (start s t:S) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
banked_launch_head start s ->clock t<=clock s ->
(forall ev rec tail,current_chain s ev rec tail ->launch_result s t ev rec /\
(active_child t ev ->executing_stack_state t ev rec) /\
(~active_child t ev ->forall base stack older,nested_frames base stack ((ev,rec)::older) ->parked_bank(memory t)ev rec older=true)) ->
(forall e,active_child s e ->~active_child t e ->
forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->launched_record start t r /\
(forall c,active_child t c ->ready_operand_bank t c r)) ->
banked_launch_head start t.
Proof.
intros M Base U P Cut (ev & rec & tail & root & stack & Live & N & Spill & Launch & Banks) T Outcome Origin.
destruct(proj1 Live)as(E & R & _).
assert(C:current_chain s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Outcome ev rec tail C)as((Obs & _ & Route) & Active & Extra).
destruct(preserve_driver_chains start s t root stack ev rec tail N Spill Launch T Obs)as(Sp & La).
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
destruct Route as[(Et & Ct & _)|(child & fresh & kind & m & Et & Ct & Fr & Sep & Below & NZ & Link & _)].
- exists ev,rec,tail,root,stack;exact(conj(Active Et)(conj N(conj Sp(conj La Old)))).
- assert(Diff:~active_child t ev).
{ unfold active_child in *;intro A;rewrite Et in A;injection A as <-;lia. }
pose proof(Extra Diff root stack tail N)as Parked.
destruct(Origin ev E Diff fresh Ct)as(New & Ready).
exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(launched_execution start t lower child fresh M Base U P Cut Fr Sep New (Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep)
(conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+ destruct Link as(_ & Prev & Kind & _).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+ cbn[parked_banks];rewrite Parked,Old;reflexivity.
Qed.
End Qz29a2.

Module Qz29a3.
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

Import Qz1840 Qz31a Qz2f4 Qz316 Qz5dd Qz78e Qz40a.

Lemma dispatch_allocated {F}(s t:state 64 F):
mapped s ->evaluate(frame_dispatch_call,s)=(None,t) ->
forall low,allocated_through low(globals s) ->allocated_through low(globals t).
Proof.
intros M Run low A.
refine(resuming_marked_heap_floor frame_dispatch_call s t low None (proj1 M) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
Qed.
End Qz29a3.

Module Qz29a4.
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
Import Qz21c2 Qz29a3 Qz13d2 Qz13d6 Qz1b19 Qz1bf Qz46 Qze5 Qz1b09 Qz17 Qz13a3 Qz90 Qz1b00 Qz1b10 Qz1b03 Qz1c40 Qz1b90 Qz1b0a Qz5 Qz67b Qz162 Qz1b08.
Import Qz40a.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem launch_family {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
nested_frames root stack ((ev,rec)::tail) ->heap_ptr_at s hp ->
xinv ev rec tail l s ->reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
preserves_regions s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) ->
parked_packets s tail ->observed_equal s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
packet_state t ev rec tail /\parked_packets t tail /\
reserved_chain t bs tx msg fence first ((ev,rec)::tail).
Proof.
intros D Mono N Hp (Stack & Pack & _) (owns & R & Own) Pass Heap Park Obs Hot.
pose proof Pack as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,owned_packet_cell s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:full_packet s p r)by exact(tail_full_push s ev rec tail Act Tl p r I).
assert(Pr:frame_record p).
{ destruct I as[E|I];[injection E as <- <-;exact Fr|exact(proj2(nested_records_above _ _ _ _ _ N p r I))]. }
destruct(pair_cells_above s p r hp (full_pair s p r Full) Hp Pr x Cell)as[H|H].
- destruct(packet_heap_reserved s p r hp x (full_pair s p r Full) Pr Hp Cell H)as(b & len & Seg & C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+ injection E as <- <-;apply Hot;[exact Cell|pose proof(executing_stack_floor s ev rec Stack);lia].
+ destruct(nested_records_above _ _ _ _ _ N p r I)as(A & _);apply High;lia. }
split.
-
exact(packet_state_precise s t root stack ev rec tail hp N Pack Hp D Mono
(Keep ev rec (or_introl eq_refl)) High (fun p r b len I=>Heap p r (or_intror I) b len)).
- split;[exact(parked_packets_frame s t root stack ev rec tail N Tl Park High)|].
destruct(Pass owns R)as(more & T & Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(relocated_back s t p r b len (tail_full_push s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O & B);exact(conj(Add b len O)B).
Qed.
End Qz29a4.

Module Qz29a5.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz2247 Qz2061 Qz2924 Qzd62 Qz13d2 Qz1a85 Qz2016 Qz46 Qz13a3 Qz1b00 Qz1b10 Qz1b08.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>tail_separated t frames bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma launch_family_rows (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->
observed_equal s t ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->Frozen s t p) ->
Family t ((ev,rec)::tail).
Proof.
intros N (Act & Tl & _) Obs Hot FrozenAll p r I.
destruct(FrozenAll p r I)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h q P Q Reg b len d k Alloc.
refine(Apart h q P Q Reg b len d k _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct I as[Pair|I].
- injection Pair as <- <-;exact(packet_headers_preserved s t ev rec Fr Act Hot b len Alloc).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fp).
refine(parked_allocations_high s t ev p r _ Fp Above (Tl p r I) b len Alloc).
intros x H;apply Obs;split;[now right|intro Eq;subst x].
rewrite frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia.
Qed.



End Family.
End Qz29a5.

Module Qz29a6.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz2247 Qz2061 Qz2924 Qzd62 Qz13d2 Qz1a85 Qz2016 Qz46 Qz13a3 Qz1b00 Qz1b10 Qz1b08.
Import Qz29a4 Qz29a5 Qz284f Qz284d Qz29a3 Qz21c2 Qz22f6 Qz2063 Qz1c99 Qz1b68 Qz2e3 Qz250 Qz1bf Qz1b09 Qz1b90 Qz67b Qz17 Qz5 Qz1b0a Qzd8a Qz50 Qz1b19 Qz40a Qz162 Qz90 Qz1c5.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>tail_separated t frames bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).


Definition launch_writes (s t:S) ev (rec:word 64) tail :=
preserves_regions s t bs tx msg fence first /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,relocated_segment s p b len ->
forall x,contained_word b len x ->memory t x=memory s x) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->Frozen s t p).

Theorem launch_step (start s t:S) hp:
mapped s ->heap_ptr_at s hp ->reserved_full_head start s bs tx msg fence first ->
record_launch (dec_clock s)t -> launch_history s t ->banked_launch_head start t ->
(forall ev,active_child s ev ->~active_child t ev ->forall c r,active_child t c ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->full_packet t c r /\packet_placement t c r) ->
(forall ev rec tail,current_chain s ev rec tail ->launch_writes s t ev rec tail) ->
reserved_full_head start t bs tx msg fence first /\
forall c r frames,current_chain t c r frames ->Family t frames.
Proof.
intros M Hp ((Bank & X) & Res) (pc & op & u & _ & _ & _ & _ & Site & Call & End) (Order & Hist) BankT Child Writes.
destruct Bank as(ev & rec & tail & root & stack & Live & N & Spill & _).
destruct(proj1 Live)as(E & R & _).
assert(C:current_chain s ev rec tail)by exact(conj E(conj R Spill)).
destruct(X ev rec tail C)as((l & Inv) & Park).
destruct(Hist ev rec tail C)as(Meter & Place & Hot & Empty).
destruct(Writes ev rec tail C)as(Pass & Heap & Rows).
pose proof(proj1 Meter)as Obs.
assert(D:memaddrs t=memaddrs s).
{ change(memaddrs(state_frame t)=memaddrs s);rewrite End;exact(proj1(evaluate_invariants _ _ _ _ Call)). }
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals t)).
{ intros low A;change(allocated_through low(globals(state_frame t)));rewrite End.
exact(dispatch_allocated (Qz1c2.frame_call_state (before_selection (dec_clock s)) pc) u M Call low A). }
destruct(launch_family s t root stack ev rec tail l bs tx msg fence first hp D Mono N Hp Inv
(Res ev rec tail C) Pass Heap Park Obs Hot)as(Pack & Away & Held).
destruct(launch_reassemble start s t ev rec tail root stack bs tx msg fence first C N Meter BankT
Order Pack Away Held (proj1 Place) (fun Ne=>conj(Empty Ne)(Child ev E Ne)))as(Full & Shape).
split;[exact Full|].
pose proof(launch_family_rows bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail root stack
N (proj1(proj2 Inv)) Obs Hot Rows)as All.
intros c r frames Chain;destruct(Shape c r frames Chain)as[-> | ->];[|exact All].
intros p q I;exact(All p q(or_intror I)).
Qed.
End Family.
End Qz29a6.

Module Qz29a7.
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
Import Qz993 Qzd6b Qzdf9 Qz1ef5 Qz1ef6 Qz1a55 Qz1ef7 Qz1a59 Qz1a6b Qz1f21 Qz1ef9 Qzd62 Qzdb Qz3 Qz1 Qz994 Qz1a85 Qzd57 Qz17 Qzdfe Qz1aa8 Qz50 Qz18bb Qz5 Qz9fd Qz9ec Qz179f Qz6b0 Qz162 Qzd66 Qz889 Qze1d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz4b Qz67b Qzf0b.

(* Only words in the selected intervals must stay fixed. All registered
   intervals must remain separated, including those outside the selection. *)
Definition packet_reservations {F}(x y:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):Prop:=
forall X,runtime_tables_owning x bs tx msg fence first X ->
runtime_tables_owning y bs tx msg fence first X /\
forall b len a,X b len ->sel b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory y a=memory x a.

Lemma packet_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:
state_frame y=state_frame x ->packet_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(preserve_reservations_frame x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal (@memory _ _) E:memory y=memory x).
Qed.

Lemma packet_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:
packet_reservations x y bs tx msg fence first sel ->
packet_reservations y z bs tx msg fence first sel ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry & I);destruct(B X Ry)as(Rz & J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma packet_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:
preserves_reservations x y bs tx msg fence first ->
(forall a,w2n msg+176<=w2n a ->w2n a+8<=w2n heap_limit ->memory y a=memory x a) ->
packet_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b len a O S L (Lo & Hi);destruct(Fit b len O)as(_ & _ & Bound);apply K;lia.
Qed.
End Qz29a7.

Module Qz29a8.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qz2565 Qz29a6 Qz21b3 Qz2063 Qz29a7 Qz2061 Qz2924 Qz1f58 Qz1f41 Qzd62 Qz2016 Qz2e3 Qzd8a Qz1b0a.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>tail_separated t frames bs pl rows n bo arr tx log buf address msg fence first lo (F:=HostMemory.HostMemory)).

Lemma launch_layout_packet (s t:S) start ev kb p:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->Frozen s s p ->
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Frozen s t p.
Proof.
intros Layout Logs E Packet Step.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Logs E)
as(ws & item & L0 & Placed & (Gap0 & Act) & Live & Cache).
destruct(packet_live_rows s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Packet)
as(items & Rows & Apart).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)
as(L & Common & Sub).
assert(Gap:destruct_gap s bs pl bo tx log msg fence L item).
{ split.
- intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg).
- intros parent A r I;exact(Act parent A r(proj1(Sub r I))). }
exact(frozen_from_rows s t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(proj1(Step ws item L Placed Gap Common Cache))(fun r I=>Apart r(proj2(Sub r I)))).
Qed.

Definition launch_segments (s:S) frames b len :=
exists p r:word 64,List.In(p,r)frames /\relocated_segment s p b len.

Lemma launch_write_layout (s t:S) start ev rec tail kb:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
current_chain s ev rec tail ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_reservations s t bs tx msg fence first (launch_segments s ((ev,rec)::tail)) ->
launch_writes bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail.
Proof.
intros ((Bank & Reserve) & _ & Tail) Chain Layout Logs Step Keep.
split.
- intros X R;exists X;exact(conj(proj1(Keep X R))(fun b len H=>H)).
- split.
+ destruct(Reserve ev rec tail Chain)as(X & R & Own).
intros p r I b len Seg a Cell.
destruct(Own p r I b len Seg)as(H & Floor).
exact(proj2(Keep X R)b len a H (ex_intro _ p(ex_intro _ r(conj I Seg))) Floor Cell).
+ intros p r I.
refine(launch_layout_packet s t start ev kb p Layout Logs (proj1 Chain) _ Step).
destruct I as[Eq|InTail].
* injection Eq as <- <-;exact(proj2(proj1 Logs) ev (proj1 Chain)).
* exact(Tail ev rec tail Chain p r InTail).
Qed.
End Family.
End Qz29a8.

Module Qz29a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cb6 Qz1ef1 Qz2565 Qz2566 Qz29a7 Qz1ef3 Qzd62 Qz3 Qz2f5 Qz1 Qz1caf Qz2df Qz1bf Qz473 Qzd57 Qz45b Qz1ca8 Qz17 Qz90 Qz10 Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz1a51 Qz5 Qzc Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition launch_write_effect (s u:S) bs pl rows n bo arr tx log buf address msg fence first lo kb sel :=
destruct_layout_step s u bs pl rows n bo arr tx log buf address msg fence first lo kb /\
packet_reservations s u bs tx msg fence first sel.

Lemma launch_effect_frame (s t u:S) bs pl rows n bo arr tx log buf address msg fence first lo kb sel:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame u=state_frame t ->
launch_write_effect s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
launch_write_effect s u bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After E (Step & Held);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t u E Step).
- exact(packet_reservations_trans s t u _ _ _ _ _ _ Held(packet_reservations_frame t u _ _ _ _ _ _ E)).
Qed.
Lemma launch_write_dispatch (s u:S) sel op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>launch_write_effect s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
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
exact(launch_effect_frame s t (set_locals (locals s) z) bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(launch_effect_frame s t entry bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin Layout)
as(Live & Held).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(launch_effect_frame s last u bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After End).
split.
2:{ refine(packet_reservations_trans s entry last _ _ _ _ _ sel Held _).
apply packet_reservations_low.
- intros X R;refine(runtime_tables_heap_frame entry last _ _ _ _ _ _ R D B _ _).
+ intros key I;apply Keys;exact I.
+ intros a H;apply Words;lia.
- intros a _ H;apply Words;change(w2n heap_limit)with scratchStart in H;lia. }
intros ws item items Placed Sep Seed Prefix.
destruct(Live ws item items Placed Sep Seed Prefix)as(Rows & Cache).
split.
2:{ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia. }
apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.
End Qz29a9.

Module Qz29aa.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Ast.

Import Qz1ef2 Qz29a6 Qz29a9 Qz29a8 Qz21b3 Qz20fd Qz2063 Qz29a7 Qz22f6 Qz1d6e Qz1f41 Qzd62 Qz3 Qz1bf Qz1c5 Qz1c2 Qz2e3 Qz473 Qzd57 Qz45b Qz17 Qz1911 Qz7e Qz50.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.
Section Family.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem launch_write_sites (start x y:S) kb ev rec tail:
mapped x ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
current_chain x ev rec tail ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
record_launch (dec_clock x)y ->
(forall pc (b:word 8) u,let en:=frame_call_state(before_selection(dec_clock x))pc in
reached frame_iteration(dec_clock x)frame_dispatch_call en ->
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->state_frame y=state_frame u ->
(w2n b=240 \/w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=245 \/w2n b=250) ->
launch_write_effect en u bs pl rows n bo arr tx log buf address msg fence first lo kb
(launch_segments x ((ev,rec)::tail))) ->
launch_writes bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail.
Proof.
intros M Before After Sep Chain Layout Logs (pc & b & u & Pc & Fetch & Price & Kind & Hit & Call & End) Rule.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof(Rule pc b u Hit Fetch Call End Kind)as Effect.
destruct(launch_effect_frame en u y bs pl rows n bo arr tx log buf address msg fence first lo kb
(launch_segments x ((ev,rec)::tail)) Before After End Effect)as(Rows & Reservation).
refine(launch_write_layout bs pl rows n bo arr tx log buf address msg fence first lo x y start ev rec tail kb
Sep Chain Layout Logs _ _).
- intros ws item L Placed Gap Seed Prefix.
apply(Rows ws item L (cache_placed_eq x en ws bs eq_refl Placed) Gap
(rows_frame_step x en bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo L Before After eq_refl Seed)
(cache_frame_eq x en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl Prefix)).
- exact(packet_reservations_trans x en y _ _ _ _ _ _ (packet_reservations_frame x en _ _ _ _ _ _ eq_refl) Reservation).
Qed.
End Family.
End Qz29aa.

Module Qz29ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz29a9 Qz29a7 Qz25f2 Qz21c6 Qz1a59 Qzd57 Qz1a51 Qz5 Qz13e9.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Import panLang.

Import HostMemory.

Lemma refund_reservations {F}(s t:state 64 F) bs tx msg fence first sel:
refund_path s t ->packet_reservations s t bs tx msg fence first sel.
Proof.
intros Path;apply packet_reservations_low.
- induction Path as[x y (Gl & D & B & Low)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
+ intros X R;refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low);intros;now rewrite Gl.
+ destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
intros X R;refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;apply in_or_app;now right.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
intros X R;refine(runtime_tables_heap_frame x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ exact(preserve_reservations_trans x y z _ _ _ _ _ IH J).
- intros a _ H;apply(refund_below_scratch s t Path);exact H.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma refund_launch_effect (s pre t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb sel:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
launch_write_effect s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
refund_path pre t ->
launch_write_effect s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After (Live & Held) Path;split.
- intros ws item L Placed Gap Seed Prefix.
destruct(Live ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(conj(refund_rows pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows)
(refund_cache pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Cache)).
- exact(packet_reservations_trans s pre t _ _ _ _ _ _ Held(refund_reservations pre t _ _ _ _ _ _ Path)).
Qed.
End Qz29ab.

Module Qz29ac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz29ab Qz2245 Qz29a9 Qz2316 Qz225a Qz21c1 Qz28c3 Qz2322 Qz223e Qz223d Qz1f41 Qz2244 Qzd62 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qzd8a Qz113c Qz1c39 Qz1c32 Qzd57 Qz2f0 Qz45b Qz1c3b Qz45f Qzf42 Qz191 Qz17 Qz946 Qz971 Qzdfe Qz2ff Qz60f Qz1911 Qzf54 Qz7e Qz9ff Qz50 Qz51 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz5f Qz64.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_write_exit sel input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let W:=fun x=>launch_write_effect s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
(forall pre rr,evaluate(started_prefix(function_body f0),h)=(rr,pre) ->launch_flow rr ->
Live ev rec (ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout W Write Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->W pre ->rejection_tail pre t ev ->
W t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(refund_launch_effect s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c39.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(launch_effect_frame s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre LiveP (Write pre None Run I LiveP) (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP (Write t _ Early eq_refl LiveP)(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP (Write pre None Run I LiveP) (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End Qz29ac.

Module Qz29ad.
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
Import Qzd6b Qz1cba Qz2579 Qz29a9 Qz21b1 Qz1a59 Qz1f41 Qz2157 Qzd62 Qz16f4 Qzd57 Qz260 Qz1ccc Qz11fa Qz14f4 Qzdea Qz5 Qz67b Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma world_launch (start origin x z:S) sel hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
launch_write_effect origin x bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
launch_write_effect origin z bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (Step & Hold).
pose proof(Keep ws item (proj1 Cache))as Mem.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
2:{ intros X R;destruct(Hold X R)as(Rx & Stay);split.
- refine(layout_reservations x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ X Rx).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros b len a Own Pick Low Cell;rewrite <-(Stay b len a Own Pick Low Cell).
destruct Rx as(cursor & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(heap_fold x hp cursor P H)as Eq;subst cursor.
destruct(Fit b len Own)as(_ & _ & Bound);unfold contained_word in Cell;apply Mem;lia. }
intros w q list0 Place Sep0 Seed Initial.
destruct(Step w q list0 Place Sep0 Seed Initial)as(Old & Data).
destruct(live_cache_unique x ws item w q (proj1 Cache)(proj1 Data))as(-> & ->).
split.
2:{ pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(heap_fold x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (Keys (strlit "ws")ltac:(cbn;tauto)) D B0 _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
destruct Cache as (_ & _ & _ & q & o & f & w & L & Sep).
pose proof(heap_fold x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)]. }
clear Rows;rename Old into Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm list0
Rows Lay After D B0 _ Bs Ts _ (ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qz29ad.

Module Qz29ae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz223f Qz2240 Qz224f Qz25f5 Qz1f41 Qz1918 Qzd62 Qz3 Qzf95 Qze5 Qz113c Qz1bb9 Qzd57 Qz45b Qz1bed Qz1f2a Qzf42 Qz17 Qz1c0b Qz31f Qz7e Qz5 Qz1d Qz1a2 Qz5f.
Import Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz29a7 Qz2255 Qzde9 Qz1aab Qz67b Qz1 Qz13ce.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma launch_fresh_packet sel (x t:S) bs tx msg fence first:
fresh_step x t ->packet_reservations x t bs tx msg fence first sel.
Proof.
intros (hp & stop & Frame & _) X R;split;[exact(owning_heap_frame x t _ _ _ _ _ _ hp stop R Frame)|].
intros ptr len a I _ _ Cell.
destruct R as(q & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
destruct(Fit ptr len I)as(_ & _ & Bound);apply Keep;unfold contained_word in Cell;lia.
Qed.
Lemma launch_expand_packet sel (start x t:S) ev rec site args p ls rt r bs tx msg fence first:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
packet_reservations x t bs tx msg fence first sel.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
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
apply packet_reservations_low.
- intros X R;pose proof R as(hp & _ & _ & _ & H & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(owning_heap_frame x t bs tx msg fence first X hp hp R _).
constructor;[exact H|unfold heap_ptr_at;rewrite(Keys _ (or_introl eq_refl));exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply Low;change(w2n hp<=scratchStart)in Max;lia.
- intros a _ H;apply Low;exact H.
Qed.
End Qz29ae.

Module Qz29af.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz1cb5 Qzd6b Qzd62 Qz1bf9 Qz1 Qz13ce Qz436 Qz17 Qz1aa8 Qz1aa4 Qz60f Qz7e Qz1a3 Qzd6c Qzf0b Qz5 Qz1d6a Qz1d Qz1cb2 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz29a7 Qz18bb Qz67b.
Theorem launch_account_packet sel input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
packet_reservations en z bs tx msg fence first sel.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz & ROz & Fz).
split;[exact(runtime_table_restriction z bs tx msg fence first O owns(fun ptr len I=>or_introl I) ROz)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Fz;split;[unfold contained_word in Cell;lia|exists ptr,len;exact(conj(or_introl Part)Cell)].
Qed.
End Qz29af.

Module Qz29b0.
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


Import Qz2221 Qz29a7 Qz18bb Qz67b.
Theorem launch_code_packet {F} sel(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Prefix).

assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(owning_data_same s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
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
destruct(owning_linked_transaction_read_mark u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h (owning_state_frame z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia) Mu Key Write)as(Imid & _ & Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+ exact(runtime_table_restriction t bs tx msg fence first O owns(fun b len I=>or_introl I)
(owning_data_same mid t _ _ _ _ _ _ Imid All D B)).
+ intros ptr len a Part _ High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a (or_introl Part) Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold contained_word in Cell;lia.
Qed.
End Qz29b0.

Module Qz29b1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1157 Qz1d6c Qz21c2 Qz21c4 Qz2221 Qzd62 Qz3 Qz1 Qz13ce Qz1d74 Qz1d75 Qz436 Qz22 Qzd57 Qz1192 Qz1155 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz50 Qz1a3 Qzd6c Qz5 Qz1d Qz9ec Qz1a2 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz29af Qz29b0 Qz29a7 Qz2235 Qz116d Qz1170.
Lemma packet_after_frame {F}(x y z:state 64 F)bs tx msg fence first sel:
state_frame z=state_frame y ->packet_reservations x y bs tx msg fence first sel ->
packet_reservations x z bs tx msg fence first sel.
Proof. intros E R;exact(packet_reservations_trans x y z _ _ _ _ _ _ R(packet_reservations_frame y z _ _ _ _ _ _ E)). Qed.
Theorem launch_ext_packet sel input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
packet_reservations ex ef bs tx msg fence first sel.
Proof.
intros D start Sys Visit U P Time Sponge Gap After RM C Idx Order Addr Mode Run.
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
pose proof(launch_account_packet sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(packet_reservations_trans ex en z _ _ _ _ _ sel (packet_reservations_frame ex en _ _ _ _ _ _ eq_refl) CacheZ)as PostZ.
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(packet_after_frame ex last1 ef bs tx msg fence first sel Ft1).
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
pose proof(launch_code_packet sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order) Me2 Sk Body2)as Keep.
pose proof(packet_reservations_trans ex en2 z2 _ _ _ _ _ sel (packet_after_frame ex z en2 _ _ _ _ _ sel eq_refl PostZ) Keep)as Cache2.
apply(packet_after_frame ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(packet_after_frame ex u2 last2 bs tx msg fence first sel Final(packet_after_frame ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End Qz29b1.

Module Qz29b2.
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

Import Qz29a7 Qz18bb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma launch_warm_packet sel (s t:S) ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->mapped s ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s (load_table(memory s)ev 168) addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros Fr M Setup RelKey Addr Run owns Rt.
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
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv O BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first O eq_refl RO) (or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall)
as(Post & Keep & _).
split.
- exact(runtime_table_restriction t bs tx msg fence first O owns(fun b len I=>or_introl I)
(owning_state_frame fin t bs tx msg fence first O Ft Post)).
- intros b0 len a Part _ _ Cell;rewrite(f_equal memory Ft:memory t=memory fin).
exact(Keep b0 len a (or_introl Part) Cell).
Qed.
End Qz29b2.

Module Qz29b3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225a Qz2322 Qz232f Qz25ed Qz1f41 Qz21ae Qzd62 Qz3 Qz1569 Qz13ce Qz436 Qz22 Qzd57 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.
Import Qz1f2a.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz29b1 Qz29b2 Qz29a7 Qz224f Qz5f Qzf42 Qze5 Qz45b.
Lemma launch_lookup_packet sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target & Addr & Mode).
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
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(packet_reservations_trans x en z _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ _ eq_refl)
(launch_ext_packet sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After RM C Idx Order Addr Mode Run)).
Qed.

Lemma launch_warm_call sel (x z:state 64 HostMemory.HostMemory) ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:
mapped x ->frame_record ev ->guest_arenas x ->executing_stack_state x ev rec ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros M Fr Ga Sx Root Enter Body Fl (addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(setup_message bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
exact(packet_reservations_trans x en z _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ _ eq_refl)
(launch_warm_packet sel en z ev rec addr rv bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Fr M Setup Rel Arg Body)).
Qed.
End Qz29b3.

Module Qz29b4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz285a Qz2241 Qz2316 Qz21c8 Qz225a Qz232e Qz21c1 Qz2251 Qz236d Qz2255 Qz238d Qz2322 Qz232f Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qz224e Qzd62 Qzdb Qz3 Qz1569 Qzf91 Qzf8d Qz13ce Qze5 Qz2bf Qz113c Qzd57 Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qz944 Qz11d3 Qz2ff Qz31f Qz7e Qz50 Qz51 Qz255 Qz5 Qz1d Qzf70 Qz1a2 Qz2077 Qz2075 Qz5f Qz64.
Import Qz29a7 Qz29ab Qz29ae Qz29b3 Qz29b1.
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

Lemma quiet_reservation sel start h pre f0 r ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz1d.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>packet_reservations s x bs tx msg fence first sel in
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
Init Safe Price Layout Lookup Seed.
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
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(packet_reservations_trans s x z _ _ _ _ _ sel Lx(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0))))(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx0(launch_expand_packet sel start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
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
Live ev rec a y ->Qz7e.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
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
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx0(launch_warm_call sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga (proj1(proj2 Wa)) Lx Enter Body Good Key)). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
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
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(packet_reservations_trans s u y _ _ _ _ _ sel Su(refund_reservations u y _ _ _ _ _ sel (refund_memory u y _))).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(packet_reservations_trans s u y _ _ _ _ _ sel Su(launch_fresh_packet sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (packet_after_frame s x en _ _ _ _ _ sel eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(packet_reservations_frame s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz29b4.

Module Qz29b5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz225a Qz21c1 Qz238d Qz28c2 Qz285b Qz2322 Qz1f41 Qzd62 Qz3 Qz13ce Qz436 Qze5 Qz113c Qz22 Qzd57 Qz45f Qzf42 Qz17 Qzdfe Qz60f Qz7e Qz50 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz5f.
Import Qz29b4 Qz29b3 Qz29a7 Qz232f.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma quiet_reservation_prefix sel input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
packet_reservations s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.
enough(A:Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\packet_reservations s pre bs tx msg fence first sel)by exact(proj2(proj2 A)).
refine(quiet_reservation s bs pl rows n bo arr tx log buf address msg fence first lo
sel start h pre f0 r ev rec Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec Flow
Before After M Buf Arena Mx Fr Gap St Init Safe Pricing _ Seed).
intros site args x p ls rt v z StX Handles Here At Enter Run Key. split.
- exact(record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap StX Handles Here At Enter Run Key).
- intros R;exact(packet_reservations_trans s x z _ _ _ _ _ sel R
(launch_lookup_packet sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap StX Handles Here At Enter Run Key)).
Qed.
End Loss.
End Qz29b5.

Module Qz29b6.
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
Import alignment.
Import Parameters.
Import Qz239c Qz238c Qz1a44 Qz2245 Qz29a9 Qz25ef Qz2100 Qz21b1 Qz2372 Qz2388 Qz29a7 Qz2256 Qz2374 Qz25f1 Qz29ac Qz2430 Qz2248 Qz224f Qz23d4 Qz1f41 Qz2398 Qz29ad Qz25fb Qzd62 Qzdb Qz3 Qz13ce Qz436 Qz1bf Qzdf8 Qz2e3 Qzd8a Qz473 Qz1ba9 Qzd57 Qz1ad0 Qz45f Qz17 Qz2a3 Qz90 Qz2ff Qz1c3f Qz60f Qz7e Qz9ff Qz50 Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz162 Qz4b.
Import Qz29b5.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_dispatch_writes sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
launch_write_effect s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _)
Layout SP (stop & Hstop & Al & Lim).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_write_dispatch s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(quiet_write_exit s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) _ _).
{ intros pre rr Prefix Fl ((_ & ((Data & _) & _)) & _).
split;[|exact(quiet_reservation_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h pre (opcode_decl op) rr ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Prefix Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)))].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held (value & Result) ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(reduce_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(reduce_price s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(quiet_setup_failure s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L)) h (opcode_decl op) pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
assert(Log:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X))))). }
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (eq_sym(f_equal fst Data))
(upper_spill s pre ev rec tail root stack Chain N Up)))). }
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:heap_ptr_at mid stop).
{ change(heap_ptr_at(state_frame mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(world_launch start s pre mid sel top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al (conj Growth Lim) _ _ _ Before After _ LayoutPre Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache) Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia) He HighTop a0 Above Below).
Qed.
End Qz29b6.

Module Qz29b7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz23c8 Qz23ca Qz2245 Qz2316 Qz1f44 Qz225a Qz2980 Qz21c1 Qz242d Qz2322 Qz25f2 Qz223e Qz1f41 Qz21ae Qz2244 Qzd62 Qz1ca3 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qz248 Qzd8a Qz473 Qz113c Qz1c32 Qzd57 Qz45b Qz45f Qzf42 Qz191 Qz17 Qzdfe Qz60f Qz1911 Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz5f Qz64.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_storage_exit input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(paid_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->Layout pre ->rejection_tail pre t ev ->
Layout t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(refund_storage start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP L(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
pose proof(reached_return_time _ _ _ _ A)as T.
destruct(evaluate(begin_generic,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(storage_layout_frame start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L)).
Qed.
End Loss.
End Qz29b7.

Module Qz29b8.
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
Import Qz1a59 Qz1aa4 Qz18bb.
Import Qz1cb5 Qzd6b Qz2f9 Qz2a0 Qz1eee Qz2335 Qz25d4 Qz9b7 Qz3 Qz1 Qz250e Qz437 Qz436 Qz22 Qzea5 Qz186f Qz17 Qz946 Qz1aa8 Qz195 Qz1aad Qz2ff Qz60f Qz60 Qz7e Qz12f9 Qzf17 Qz50 Qzc2c Qza12 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qzae9 Qz1d Qz162 Qz1cb2.
Import Qz29a7 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Theorem launch_optional sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,((account_key_phase true s tx key /\account_block_key s bs key) \/
(table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key)) ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Keys Ka RM.
enough(Out:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first X /\
forall ptr len a,X ptr len ->w2n msg+176<=w2n ptr ->contained_word ptr len a ->memory t a=memory s a).
{ split;[exact(proj1(Out _ RM))|].
intros X RX;destruct(Out X RX)as(_ & R & K);split;[exact R|intros ptr len a I _;exact(K ptr len a I)]. }
intros X RX.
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
enough(R:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning t bs tx msg fence first O /\frozen O bs s t).
{ destruct R as(Post & Own & Keep);split;[exact Post|].
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Own)|].
intros ptr len a Part High Cell;pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply Keep;split;[unfold contained_word in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)]. }
destruct Keys as[(Kp & Kb)|(Kp & Kb)].
- exact(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen (function_body guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run).
Qed.
End Qz29b8.

Module Qz29b9.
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
Import Qz1cb5 Qzd6b Qz2f9 Qz2a0 Qz1eee Qz2335 Qz25d4 Qz9b7 Qz3 Qz1 Qz250e Qz437 Qz436 Qz22 Qzea5 Qz186f Qz17 Qz946 Qz1aa8 Qz195 Qz1aad Qz2ff Qz60f Qz60 Qz7e Qz12f9 Qzf17 Qz50 Qzc2c Qza12 Qz2041 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qzae9 Qz1d Qz162 Qz1cb2.
Import Qz29b8 Qz29a7 Qz29b1 Qz1aab Qz67b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Theorem launch_resident sel input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
88<=w2n ws ->w2n ws+40<=w2n bs ->G s ->witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->packet_reservations s t bs tx msg fence first sel.
Proof.
intros D start G main Map Sys Path U P Low EndWs Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(runtime_msg_state_frame a b bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last /\packet_reservations en last bs tx msg fence first sel).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(launch_optional sel input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Root At) U P Get ltac:(lia) Sponge key (or_intror(conj Tx Bs)) (Ad _ Addr) GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid /\packet_reservations (set_locals ls(dec_clock s)) mid bs tx msg fence first sel).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
destruct Tm as(Tm & Kept).
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
refine(packet_after_frame s u t _ _ _ _ _ sel (eq_trans Frame(direct_return_frame _ _ _ _ End)) _).
refine(packet_reservations_trans s mid u _ _ _ _ _ sel
(packet_reservations_trans s _ mid _ _ _ _ _ sel (packet_reservations_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ sel eq_refl) Kept) _).
refine(packet_reservations_trans mid b u _ _ _ _ _ sel (packet_reservations_frame mid b _ _ _ _ _ sel eq_refl) _).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|apply packet_reservations_frame;reflexivity].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(hp & os & fs & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site Ptr A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
intros X R;split;[exact(owning_heap_frame b u _ _ _ _ _ _ hp next R Alloc)|].
intros ptr len q I _ _ Cell.
destruct R as(q0 & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len I)as(_ & _ & Bound).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
apply Keep;unfold contained_word in Cell;lia.
Qed.
End Qz29b9.

Module Qz29ba.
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
Import Qz1cb5 Qzd6b Qz464 Qz1d6c Qz1eee Qz2565 Qz2233 Qz2437 Qz24bb Qz242d Qz1a59 Qz25d4 Qz1f41 Qz25fd Qz109f Qz9b7 Qzd62 Qz3 Qz1 Qz436 Qz46 Qz22 Qzd57 Qz1192 Qzea5 Qz186f Qz17 Qz946 Qzdfe Qz13a3 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz100d Qz1d Qz162 Qz1cb2 Qz4b.
Import Qz29b8 Qz29a7 Qz29ab Qz25f2 Qz21c6.
Import Qz29b1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem launch_alive sel ws input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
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
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->packet_reservations en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Low End Work Run.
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
pose proof(proj2(launch_optional sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_introl(conj Kp Kb)) eq_refl (proj1 I)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(packet_after_frame en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(packet_reservations_trans en y last _ _ _ _ _ sel (packet_reservations_trans en x y _ _ _ _ _ sel (packet_reservations_frame en x _ _ _ _ _ sel eq_refl) Keep) (refund_reservations y last _ _ _ _ _ sel (refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Qz29ba.

Module Qz29bb.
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
Import Qz2440 Qz25d9 Qz22b1 Qz25fe Qz20fd Qz21b1 Qz25d4 Qz1cc4 Qz9ff Qz1ebf Qz2157 Qz1cb5 Qz1f1f Qz12f9.
Import Qz29af Qz29b9 Qz29ba Qz29a7.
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


Theorem paid_account_packet sel input ctxt s0 k sys h op ev rec a lower kb:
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
(f=strlit "get_account" ->sender_site site=true) ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Low & End).
refine(packet_reservations_trans x (set_locals ls(dec_clock x)) z _ _ _ _ _ sel
(packet_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ sel eq_refl) _).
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

pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(launch_account_packet sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(launch_resident sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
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

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(launch_alive sel ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout (proj1 Ix) Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qz29bb.

Module Qz29bc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz285a Qz2252 Qz2862 Qz2316 Qz2863 Qz21c8 Qz232e Qz2323 Qz21c1 Qz2251 Qz236d Qz2255 Qz2440 Qz242d Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1ca3 Qzdb Qzf91 Qzf8d Qze5 Qz2bf Qz248 Qzd8a Qz473 Qz113c Qz1bed Qz45f Qz1f24 Qzf1e Qzf42 Qz944 Qz50 Qz51 Qzf70 Qz2075 Qz5f Qz64.
Import Qz29a7 Qz29ab Qz29ae Qz29b3 Qz29b1 Qz29bb Qz2375.
Import Qz225a Qz2322 Qz232f Qz25ed Qz1f41 Qz21ae Qzd62 Qz3 Qz1569 Qz13ce Qz436 Qz22 Qzd57 Qz11da Qz17 Qzdfe Qz11d3 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz255 Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.
Import Qz1f2a.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma funds_lookup_packet sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz7e.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target & Addr & Mode).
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
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(packet_reservations_trans x en z _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ _ eq_refl)
(launch_ext_packet sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After RM C Idx Order Addr Mode Run)).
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

Lemma paid_packet sel input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
packet_reservations s pre bs tx msg fence first sel.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

set(LayoutAt:=fun x=>packet_reservations s x bs tx msg fence first sel).
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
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
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(packet_reservations_trans s x z _ _ _ _ _ sel Lx(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0))))(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx0(launch_expand_packet sel start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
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
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
split.
+ exact(proj1(funds_record_lookup input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+ intros Ry;exact(packet_reservations_trans s y z' _ _ _ _ _ sel Ry
(funds_lookup_packet sel buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key)). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx0 (paid_account_packet s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)). }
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
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx0(launch_warm_call sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga (proj1(proj2 Wa)) Lx Enter Body Good Key)). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(packet_reservations_trans s u y _ _ _ _ _ sel Su(refund_reservations u y _ _ _ _ _ sel (refund_memory u y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(packet_reservations_trans s u y _ _ _ _ _ sel Su(launch_fresh_packet sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (packet_after_frame s x en _ _ _ _ _ sel eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(packet_reservations_frame s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qz29bc.

Module Qz29bd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz23c8 Qz23ca Qz2245 Qz2316 Qz1f44 Qz225a Qz2980 Qz21c1 Qz242d Qz2322 Qz25f2 Qz223e Qz1f41 Qz21ae Qz2244 Qzd62 Qz1ca3 Qz3 Qz13d6 Qz13ce Qz436 Qze5 Qz248 Qzd8a Qz473 Qz113c Qz1c32 Qzd57 Qz45b Qz45f Qzf42 Qz191 Qz17 Qzdfe Qz60f Qz1911 Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz96d Qz5f Qz64.
Import Qz29ab Qz29a9 Qz29bc.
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

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma paid_write_exit sel input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13ce.executing_stack_state s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let W:=fun x=>launch_write_effect s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->
W t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout W Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(paid_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->W pre).
{ intros pre result Run Fl.
destruct(paid_packet s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target)
as(((_ & ((Data & _) & _)) & _) & _ & Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->W pre ->rejection_tail pre t ev ->
W t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(refund_launch_effect s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP (Write t _ Early eq_refl)(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP (Write pre None Run I) Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
pose proof(reached_return_time _ _ _ _ A)as T.
destruct(evaluate(begin_generic,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(launch_effect_frame s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L (Write pre None Run I))).
Qed.
End Loss.
End Qz29bd.

Module Qz29be.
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



Import Qz21be Qz21bc Qzd59 Qzdb Qz1176 Qz99a Qz1ebf Qz1957 Qz1a51 Qz96d Qz162 Qz889.
Import Qz23e0 Qz23e1 Qz1a59 Qz60f Qz50 Qzdf8.
Import Qz21e5 Qz21e7 Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qz944.
Import Qz23e6 Qz23e7 Qz1b65 Qz4b3 Qz319 Qz31a Qz437 Qz43d Qz9e5 Qzb06 Qz4b.
Import Qz239f Qz2601 Qz23e2 Qz23e5 Qz25d4 Qzd62 Qzdff Qz3 Qz2f5 Qz1247 Qz12c7 Qz13ae Qze5 Qz13af Qzd8a Qz22 Qz45b Qz17 Qz2ff Qz945 Qz1b33 Qz467 Qz2ee Qz1b8e Qz19d Qz31f Qz7e Qz461 Qz51 Qz1c44 Qz1a3 Qz5 Qz1181 Qz1d Qzd8b.
Import Qz260e Qz2565 Qz2566 Qzd57.
Import Qz2222 Qz23e3 Qz23e8 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation Both:=(fun x:S=>Ready x /\relocation_step pre x bs tx msg fence first).
Lemma launch_growth (x y:S) hp stop:
Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros (R & K) H;split;[exact(paid_heap_growth pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
exact(relocation_trans pre x y _ _ _ _ _ K (relocation_heap x y _ _ _ _ _ hp stop H)).
Qed.
Lemma launch_emit input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Both x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(launch_growth x y hp top Init _).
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
Lemma launch_dispatch input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At (proj1 Init) Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post) X RX)|].
intros ptr len Part High q Cell.
destruct(proj2 Init X RX)as(Rx & Saved).
transitivity(memory x q);[|exact(Saved ptr len Part High q Cell)].
destruct Rx as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len Part)as(_ & _ & Bound).
exact(paid_dispatch_word input ctxt s0 k p en child bs hp q r y D Root Visit A Fr Bs Ptr Lim
ltac:(unfold contained_word in Cell;lia) ltac:(unfold contained_word in Cell;lia) Run Flow).
Qed.
Lemma launch_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(relocation_trans pre x y _ _ _ _ _ Old (relocation_data x y _ _ _ _ _ E D B)).
Qed.
Lemma launch_prologue input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Both launch_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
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
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(launch_emit input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F (launch_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev) Body).
Qed.
End Prologue.
End Qz29be.

Module Qz29bf.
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
Import Qz239f Qz23e2 Qz23e4 Qz25d4 Qzd62 Qz3 Qz2f5 Qz2df Qz2da Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qzd8a Qz2f0 Qz45b Qz17 Qz2ee Qz7e Qz50 Qz5 Qz1181 Qz1b1b Qz1b24 Qz2ed Qzed0 Qz4b.
Import Qz2222 Qz67b Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation Both:=(fun x:S=>Ready x /\relocation_step pre x bs tx msg fence first).
Lemma launch_both_frame (x y:S):state_frame y=state_frame x ->Both x ->Both y.
Proof.
intros E (R & W);split.
- exact(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(relocation_trans pre x y _ _ _ _ _ W (relocation_frame x y _ _ _ _ _ E)).
Qed.
Lemma launch_scratch (x y:S) ev rec:
Both x ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,handler_outside ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros (R & Old) Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
pose proof(paid_scratch_post pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post) X RX)|].
intros ptr len Part High a Cell.
destruct(Old X RX)as(Rx & Saved).
transitivity(memory x a);[|exact(Saved ptr len Part High a Cell)].
destruct Rx as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len Part)as(_ & _ & Roof).
assert(Bound:w2n a+8<=w2n hp)by(unfold contained_word in Cell;lia).
apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma launch_start (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Both z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(launch_both_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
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
apply(launch_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(launch_scratch st u ev rec (launch_both_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(launch_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(launch_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qz29bf.

Module Qz29c0.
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
Import Qz24c2 Qz2222.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem launch_transfer_switch input ctxt s0 k lower en r fin ev msg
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
relocation_step en t bs tx anchor fence first.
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
destruct(readable_transfer input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient (Lift _ SR)
(Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as(Tables & Keep).
exact(relocation_trans en m t _ _ _ _ _ (proj2 Pre)(proj2 Keep)).
Qed.
End Qz29c0.

Module Qz29c1.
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
Import Qz29c0 Qz2222 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).



Lemma launch_move_step input ctxt s0 k lower (en entry p:S) child cm:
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
relocation_step pre p bs tx msg fence first /\
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
relocation_step pre t bs tx msg fence first.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
assert(Init:relocation_step pre p bs tx msg fence first).
{ intros X RX;split;[exact(proj1(proj2 Seed) X RX)|].
intros b len I _ q Cell.
destruct RX as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len I)as(_ & _ & Bound).
rewrite(f_equal memory E:memory p=memory entry),Low,(f_equal fst Data:memory en=memory pre);[reflexivity|].
change(w2n hp<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
split;[exact Init|].
destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(relocation_trans pre p t _ _ _ _ _ Init _).
exact(launch_transfer_switch input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qz29c1.

Module Qz29c2.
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
Import Qz2445 Qz29be Qz29bf Qz29c1 Qz2222 Qz29a7 Qz260f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition paid_packet_entry (s t:S):Prop:=
exists entry final child cr msg out,
reached begin_generic s(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
gas_cell entry child 112=panSem.Word msg /\readable_start_mode entry child cr msg /\
transfer_arguments s entry msg /\
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).


Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).



Lemma launch_paid_packet sel input ctxt s0 k lower (en t:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_packet_entry en t ->
memaddrs t=memaddrs en ->be t=be en ->packet_reservations pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
Ptr & Mode & Args & Keys & Older) Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
enough(Out:Ready t /\relocation_step pre t bs tx msg fence first).
{ intros X RX;destruct(proj2 Out X RX)as(Rt & F);split;[exact Rt|intros ptr len q I _ High C;exact(F ptr len I High q C)]. }
apply(launch_data pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(launch_start pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
destruct(launch_move_step pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Rp & Rel).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(launch_prologue pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Rp) Body Flow TimeP _
(launch_dispatch pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
exact(conj(Move site x args body ls rt Seen Here Enter v y Call Good)
(Rel site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
Lemma launch_paid_child sel input ctxt s0 k lower (en t:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic en ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_layout_entry en t rec ->
memaddrs t=memaddrs en ->be t=be en ->packet_reservations pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & _) Dt Bt.
refine(launch_paid_packet sel input ctxt s0 k lower en t D U P Root Data Dom Byte Time Low T J Rows _ Dt Bt).
exists entry,final,child,cr,cm,out.
exact(conj At(conj Run(conj End(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Mode(conj Args(conj Keys Older)))))))))))).
Qed.
End Prologue.
End Qz29c2.

Module Qz29c3.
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
Import Qz1cc4 Qz239c Qz20b5 Qz28e6 Qz1f39 Qz1f40 Qz1a44 Qz2245 Qz28e7 Qz2388 Qz20fe Qz23a7 Qz20fd Qz23a5 Qz225a Qz232e Qz29b7 Qz21c1 Qz23a4 Qz2432 Qz243b Qz2430 Qz2616 Qz243f Qz2248 Qz1f1f Qz2398 Qz1f42 Qz2157 Qz13ce Qz1a85 Qz1bf Qz2e3 Qz473 Qz1ba9 Qz1ad0 Qz45f Qzf42 Qz2a3 Qz90 Qz9ec Qz5f.
Import Qz21b3.
Import Qz2615.
Import Qz2100 Qz25ef.
Import Qz1cb6 Qz1cba Qz239f Qz21b1 Qz2600 Qz2602 Qz23e2 Qz2603 Qz2604 Qz2445 Qz2444 Qz243e Qz260c Qz243d Qz25d4 Qz25ce Qzdb Qz3 Qz2f5 Qz13ae Qz436 Qz46 Qzdf8 Qzd8a Qz22 Qz2f0 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Import Qz260f Qz2610 Qz2611 Qz2613 Qz2614 Qz260d Qz1f41 Qz2565 Qz2566 Qzd62 Qzd57 Qz162 Qz4b.
Import Qz29bd Qz29a9 Qz29a7.
Import Qz29c2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_dispatch_writes sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
launch_write_effect s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP.
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_write_dispatch s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(paid_write_exit s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact E).
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(readable_sender s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(paid_accounts_only s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(reduce_paid_price s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ AtEn))as Clock.
assert(Aen:guest_arenas en).
{ refine(generic_arenas input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(executing_stack_data pre en ev rec Same Stack)as St.
pose proof(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X)))))as Log.

assert(PreChain:current_chain pre ev rec tail).
{ exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions (proj1 IxPre) OrderPre MarkPre)as(Tables & Journal).
pose proof(located_readable_current_key s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres)as Input.
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(readable_input_rows h pre u ev (opcode_decl op) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(readable_paid_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(paid_keys_from_path h pre u en ev (opcode_decl op) target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(paid_layout_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(cache_slot_below_block pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(live_cache_same pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
split.
- exact(paid_child_layout pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout (proj1 Held) Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt).
- exact(packet_reservations_trans s pre mid _ _ _ _ _ sel (proj2 Held)
(launch_paid_child pre bs pl rows n bo arr tx log builder msg fence first sel input ctxt s0 k lower en mid rec
D U P (reached_trans _ _ _ _ _ _ Root AtEn) Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)).
Qed.
End Qz29c3.

Module Qz29c4.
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
Import Qz21c5 Qz2579 Qz2377 Qz2345 Qz20fd Qz21c8 Qz225a Qz21c1 Qz2363 Qz235f Qz2322 Qz224f Qz1f41 Qzd62 Qz16f4 Qz436 Qze5 Qz113c Qzd57 Qz17 Qz5 Qz5f Qz4b.
Import Qz234a Qz29a7 Qz67b Qz162.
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

Variable sel:word 64->N->Prop.
Local Abbreviation Has:=(fun x=>packet_reservations s x bs tx msg fence first sel).

Theorem launch_buffers h early second:
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
Has x /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros M Steps;apply(pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit (((W & Lx & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
refine(packet_reservations_trans s x z _ _ _ _ _ sel Lx _).
pose proof(proj1(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out (proj1 I)))as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(heap_fold x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_ & _ & Top).
apply(fresh_low _ _ _ _ Out);unfold contained_word in Cell;lia.
Qed.
End Prefix.
End Qz29c4.

Module Qz29c5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c5 Qz2324 Qz22b1 Qz225b Qz225a Qz232e Qz21c1 Qz2433 Qz2432 Qz242d Qz25d9 Qz25d4 Qz223f Qz224f Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1569 Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz1cab Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1a2.
Import Qz29af Qz29b9 Qz29a7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem launch_create_account sel ws input ctxt s0 k sys h ev rec lower kb a:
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
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->packet_reservations x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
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
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
refine(packet_reservations_trans x en z _ _ _ _ _ sel (packet_reservations_frame x en _ _ _ _ _ sel eq_refl) _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(launch_account_packet sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(launch_resident sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qz29c5.

Module Qz29c6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2378 Qz21c5 Qz237e Qz2618 Qz237d Qz2324 Qz2874 Qz23c2 Qz2377 Qz21b1 Qz20fd Qz21c8 Qz225a Qz21c1 Qz235f Qz2433 Qz242d Qz2322 Qz232f Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qz2157 Qzd62 Qzdb Qz3 Qz2f5 Qz1569 Qz437 Qz2da Qz13ce Qz436 Qz1bf Qze5 Qz113c Qz22 Qzd57 Qz1bed Qz1c94 Qz400 Qz1cab Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz435 Qz5 Qz1d Qz5f.
Import Qz29c4 Qz29c5 Qz29ab Qz29ae Qz29a7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_packet_prefix sel input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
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
Live ev rec watch pre /\record_words s pre rec /\
packet_reservations s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Out:output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(address_frames_suffice s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor create_address_frame create2_address_frame).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start d frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity) At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(reached_keeps_key _ _ Cs frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(reached_keeps_key _ _ Cp frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as B.
unfold keccak_scratch_layout;rewrite A,B;exact Scratch.
}
pose proof(launch_buffers s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb Layout sel h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>packet_reservations s x bs tx msg fence first sel).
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
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(packet_reservations_trans s x z _ _ _ _ _ sel Lx(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0))))(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre (reached_root _ _) _ Run Flow).
2:{
split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(packet_reservations_frame s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(account_message s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0) Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
pose proof Layout as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block s ws bs item (proj1 Cx) Placed)as(Low & End).
exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx0
(launch_create_account s bs pl rows n bo arr tx log buf address msg fence first lo sel ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)). }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(packet_reservations_trans s x z _ _ _ _ _ sel Lx0(launch_expand_packet sel start x z ev rec site' args p ls rt v bs tx msg fence first (proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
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

Qed.
End Loss.
End Qz29c6.

Module Qz29c7.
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
Import Qz21c5 Qz20b5 Qz2327 Qz2324 Qz235d Qz28e4 Qz28e5 Qz28e6 Qz1a44 Qz28e7 Qz21b3 Qz2316 Qz20fe Qz225a Qz21c1 Qz2447 Qz2430 Qz2322 Qz1f41 Qz21ae Qz2387 Qz1843 Qzd62 Qz3 Qz1cad Qz13ce Qz436 Qz1bf Qz2b2 Qze5 Qzd8a Qz473 Qz1ba9 Qzd57 Qz45b Qz1ad0 Qz1cab Qzf42 Qz191 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz64.
Import Qz242d.
Import Qz2388 Qz13a3 Qz2e3.
Import Qz2100 Qz25ef.
Import Qz29c6 Qz29a9 Qz29a7 Qz235f Qz45f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_write_case sel (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
launch_write_effect s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->
launch_write_effect s y bs pl rows n bo arr tx log buf address msg fence first lo kb sel /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_write_dispatch sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
creation_write_case sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
launch_write_effect s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP Next.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_write_dispatch s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->launch_flow rr ->
launch_write_effect s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros pre rr Prefix Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(creation_packet_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys s lower h pre false second rr ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))as(((_ & ((Data & _) & _)) & _) & _ & Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(launch_effect_frame s pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sel Before After Y (Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz29c7.

Module Qz29c8.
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
Import Qz22b1 Qz2401 Qz1a59 Qz3 Qz1 Qz436 Qz1176 Qz17 Qz946 Qz1c87 Qz60f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz67b Qz1181 Qz1d Qz162.
Import Qz2402 Qz2345 Qz23f2 Qz1cb4 Qz2ff Qz1cb1 Qzde9 Qz16f4.
Import Qz24bf Qz2222.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Theorem launch_commit_entry input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot nonce s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last v,reached nonce s commit u /\has_word u(strlit "addr")ca /\
Tables u /\created_key u bs tx msg fence first ca /\relocation_step s u bs tx msg fence first /\
evaluate(commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\relocation_step s z bs tx msg fence first).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account_frames input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P L Arg K Floor Get ltac:(lia))as(New & Keep & Words).
exact(conj New(relocation_trans s g z _ _ _ _ _ (relocation_frame s g _ _ _ _ _ E) Keep)). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
pose proof(relocation_trans s z u _ _ _ _ _ Own (relocation_heap z u _ _ _ _ _ hp top Frame))as Step.
exists u,last,v.
exact(conj At(conj A(conj New(conj (created_key_keep s u _ _ _ _ _ _ (fun X R=>proj1(Step X R)) Key)
(conj Step(conj Body End)))))).
Qed.
End Qz29c8.

Module Qz29c9.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz993 Qzd6b Qz2a0 Qz22b1 Qz1a59 Qz23fc Qz1a5b Qzdb Qz3 Qz1 Qz17 Qz50 Qz51 Qz18bb Qze51 Qz67b Qz1181 Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz8c Qz4b.
Import Qz2222.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem launch_created_mark {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
relocation_step s t bs tx msg fence first.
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
intros X RX.
pose proof(preserve_reservations_frame s en bs tx msg fence first Entry X RX)as RE.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations en bs tx msg fence first base X (proj1 LiveE) RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key en (table_address row) addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(resident_tx_tables en fin bs tx msg fence first created_row (table_address row) addr (n2w 1)value
O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post & Protected & _).
split.
- exact(preserve_reservations_frame fin (empty_locals mid) bs tx msg fence first Exit X
(runtime_table_restriction fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros ptr len Part _ q CellIn.
change(memory(state_frame mid)q=memory(state_frame s)q).
rewrite Exit,<-Entry.
exact(Protected ptr len q (or_intror Part) CellIn).
Qed.
End Qz29c9.

Module Qz29ca.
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
Import Qz22b1 Qz23fe Qz2403 Qz2404 Qz23fb Qz2414 Qz2451 Qz1a59 Qz2416 Qz1f41 Qzd59 Qzd62 Qz3 Qz436 Qz1bf Qz1cb1 Qz1baa Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1181 Qz1d.
Import Qz29c8 Qz29c9 Qz24c1 Qz2222.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem launch_trace input ctxt s0 k d kb (entry z:S) ca lower m
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->w2n sponge_frontier<=w2n bs ->
storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped entry ->indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first ->
created_key entry bs tx msg fence first ca ->
FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
creation_trace entry ca z ->
relocation_step entry z bs tx msg fence first.
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp
(a & b & c & v0 & e & f & A & (Del & _ & rv & Done) & B & (Mark & Addr0 & val & Mk) & E & (Visit0 & Arg & ret & Run) & F).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(creation_destroy input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site (reached_trans _ _ _ _ _ _ Dispatch Del) eq_refl Layout (path_mapped _ _ _ _ M Del) Ta Ka SK Before After Done)
as(Tb & Kb & Step & High & Msg).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(resident_mark_created c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)
as(Tv & Pass0 & Hi0 & _).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv
(created_key_keep c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(reached_return_time _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(launch_commit_entry input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D (reached_trans _ _ _ _ _ _ Site At) U P Me Te Arg Ke Floor Run (N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Body & End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite Block in BG;injection BG as <-.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj1 journal_globals_fixed)) in J.
rewrite <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path (proj2 journal_globals_fixed)) in Cap.
pose proof(created_modify_commit en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit) R Ix Order Links SK K Before After J Cap Addr Kc Body)
as Write.
refine(relocation_trans entry a z _ _ _ _ _ (relocation_frame entry a _ _ _ _ _ A) _).
refine(relocation_trans a b z _ _ _ _ _ (proj2 Step) _).
refine(relocation_trans b c z _ _ _ _ _ (relocation_frame b c _ _ _ _ _ B) _).
refine(relocation_trans c v0 z _ _ _ _ _ (launch_created_mark c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk) _).
refine(relocation_trans v0 e z _ _ _ _ _ (relocation_frame v0 e _ _ _ _ _ E) _).
refine(relocation_trans e en z _ _ _ _ _ Own _).
exact(relocation_trans en fin z _ _ _ _ _ (proj2 Write) (relocation_frame fin z _ _ _ _ _ (eq_trans F End))).
Qed.
End Qz29ca.

Module Qz29cb.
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
Import Qz239f Qz22b1 Qz2425 Qz2565 Qz2566 Qz2437 Qz2614 Qz2611 Qz23e2 Qz2610 Qz242d Qz1a59 Qz1f41 Qz2612 Qzd62 Qzdb Qz3 Qz4ac Qz1247 Qz12c7 Qz13ae Qz436 Qz46 Qze5 Qzd8a Qz22 Qzd57 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d.
Import Qz29be Qz29bf Qz29c0 Qz2222.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma launch_creation_child sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
relocation_step pre entry bs tx msg fence first ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
Ready final /\relocation_step pre final bs tx msg fence first.
Proof.
intros D start U P Sys Main Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(launch_start pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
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
pose proof(relocation_trans pre entry p _ _ _ _ _ Prior (relocation_frame entry p _ _ _ _ _ E))as Initial.
pose proof(launch_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Rel.
refine(launch_prologue pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(launch_dispatch pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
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
split.
2:exact(relocation_trans pre p t _ _ _ _ _ Initial (Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz29cb.

Module Qz29cc.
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
Import Qz239f Qz2621 Qz2622 Qz241d Qz28ef Qz241e Qz241f Qz241c Qz2566 Qz21b1 Qz21b3 Qz20fd Qz260e Qz2451 Qz1a59 Qz25d4 Qz260d Qz2157 Qz2f5 Qzdc8 Qz1911 Qz50 Qz162 Qz5f.
Import Qz22b1 Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2565 Qz2437 Qz2388 Qz242d Qz1f41 Qz21ae Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz2e3 Qz1cb1 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qzf5b Qz7e Qz9ff Qz51 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz1c8.
Import Qz29cb Qz2222 Qz67b.
Import Qz28f0.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_relocation (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
destruct_layout_step s last bs pl rows n bo arr tx log buf address msg fence first lo kb /\
relocation_step z last bs tx msg fence first.

Theorem creation_launch_writes input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->creation_launch_relocation boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_relocation.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
split.
{
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
pose proof(creation_child_layout z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Last:destruct_layout_step s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
exact Last. }
assert(Initial:relocation_step z entry bs tx msg fence first).
{ intros X R;split;[exact(proj1 Sw X R)|].
intros ptr len Part _ q Cell.
destruct R as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len Part)as(_ & _ & Bound0).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold contained_word in Cell;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
pose proof(launch_creation_child z bs pl rows n bo arr tx log buf msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as(_ & Final).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
refine(relocation_trans z final last _ _ _ _ _ Final (relocation_data final last _ _ _ _ _ End _ _)).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End Qz29cc.

Module Qz29cd.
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
Import Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2437 Qz21ae Qz2b9 Qzdf8 Qz1cb1 Qzf5b Qz9ff Qz51 Qz1a51 Qz1d6a Qz1c8.
Import Qz29ca Qz29cc Qz2222 Qz2566 Qz67b.
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz235d Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz2388 Qz23ef Qz28ed Qz244d Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qzd57 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz2db.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_open_writes (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
relocation_step after y bs tx msg fence first) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem launch_open_guard op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->creation_launch_relocation start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_writes start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold creation_open_writes.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
assert(Rel:relocation_step a z bs tx msg fence first).
{ refine(relocation_trans a en z _ _ _ _ _ _
(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(runtime_tables_heap_frame a en bs tx msg fence first X R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
+ intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+ intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr0 len I)as(_ & _ & Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold contained_word in C0;lia. }
assert(EndStep:forall v,state_frame y=state_frame v ->
destruct_layout_step s v bs pl rows n bo arr tx log buf address msg fence first lo kb /\relocation_step z v bs tx msg fence first ->
destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb /\relocation_step a y bs tx msg fence first).
{ intros v E (L & H);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After v y E L).
- exact(relocation_trans a z y _ _ _ _ _ Rel (relocation_trans z v y _ _ _ _ _ H (relocation_frame v y _ _ _ _ _ E))). }
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(EndStep z E (conj Dz(relocation_frame z z _ _ _ _ _ eq_refl)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(EndStep last (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz29cd.

Module Qz29ce.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c5 Qz23a1 Qz232a Qz22b1 Qz21b1 Qz2316 Qz20fd Qz225b Qz225a Qz232e Qz244d Qz242d Qz25d9 Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qzed4 Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz1a51 Qz5 Qz1d Qz64.
Import Qz29af Qz29b9 Qz29b1 Qz29a7 Qz29ab Qz21c6.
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

Theorem launch_sender sel input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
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
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
packet_reservations pre post bs tx msg fence first sel.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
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
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cx) Placed)as(Low & End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
refine(packet_after_frame pre z post _ _ _ _ _ sel eq_refl _).
refine(packet_reservations_trans pre g z _ _ _ _ _ sel _ _).
{ refine(refund_reservations pre g _ _ _ _ _ sel (refund_memory pre g _)).
destruct Frame as(Gl & Dom & Byte & Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(launch_account_packet sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Run (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor target Kp Kb Addr).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(launch_resident sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qz29ce.

Module Qz29cf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz232c Qz232b Qz2330 Qz2316 Qz225a Qz232e Qz2322 Qz285e Qz1f41 Qz21ae Qzd62 Qz3 Qz1 Qz1cad Qz13ce Qze5 Qzd57 Qz7 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz843 Qzf83 Qzf0b Qz5 Qz64.
Import Qz29b3 Qz29a7 Qz29b1 Qz28de.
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

Variable sel:word 64->N->Prop.
Theorem creation_warm_packet (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_reservations x t bs tx msg fence first sel.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz7e.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
exact(packet_after_frame x z (set_locals (locals x)z) _ _ _ _ _ sel eq_refl
(launch_warm_call sel x z ev rec warm_args p l sh _ bs pl rows n bo arr tx log buf msg fence first
M Fr Ga (proj1(proj2 Wa)) Lx Enter Body I (ex_intro _ ca(conj Arg Safe)))).
Qed.
Definition packet_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
(storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\packet_reservations s w bs tx msg fence first sel) /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm_packet (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_reservations s post bs tx msg fence first sel ->
creation_warming post last o ->packet_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Warm.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
pose proof(storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(creation_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(packet_reservations_trans s u w _ _ _ _ _ sel (packet_after_frame s post u _ _ _ _ _ sel Eq Held)
(creation_warm_packet start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0)).
Qed.
End Loss.
End Qz29cf.

Module Qz29d0.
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
Import Qz464 Qz22b0 Qz25d9 Qz22 Qz9ff Qz12f9 Qz51 Qz1a51.
Import Qz21c5 Qz2331 Qz232b Qz28de Qz21b1 Qz2316 Qz20fd Qz225a Qz232e Qz2340 Qz261c Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz13d6 Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Import Qz29b8 Qz29cf Qz29b1 Qz29a7 Qz29ab Qz25f2 Qz21c6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Theorem launch_resident_alive sel ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->packet_reservations en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(launch_optional sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge target (or_intror(conj Tk Bk)) eq_refl (proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(packet_after_frame en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(packet_reservations_trans en y last _ _ _ _ _ sel (packet_reservations_trans en x y _ _ _ _ _ sel (packet_reservations_frame en x _ _ _ _ _ sel eq_refl) Keep) (refund_reservations y last _ _ _ _ _ sel (refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal (fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition packet_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\packet_reservations s v bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive_packet input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
packet_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
packet_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & (LayoutX & Res) & _ & High & (owns & R & Own) & Run & Exit).
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
split.
2:{ refine(packet_after_frame s z v _ _ _ _ _ sel eq_refl (packet_reservations_trans s en z _ _ _ _ _ sel
(packet_after_frame s w en _ _ _ _ _ sel eq_refl Res) _)).
exact(launch_resident_alive sel ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qz29d0.

Module Qz29d1.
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
Import Qz2344 Qz2342 Qz232b Qz28df Qz2343 Qz2318 Qz225a Qz25f2 Qz21c6 Qz1f41 Qzd62 Qzdb Qz1 Qze5 Qz1c32 Qzd57 Qz17 Qzed4 Qz2ff Qz7e Qz50 Qz1a3 Qzf0b Qz5.
Import Qz29d0 Qz28e0 Qz29ab Qz29a7.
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

Variable sel:word 64->N->Prop.
Definition packet_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\packet_reservations s v bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_deploy_packet start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
packet_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\packet_reservations s v bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last) \/
packet_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split;[|exact(refund_trans v final last (gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))].
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(packet_reservations_trans s v u _ _ _ _ _ sel (proj2 Lv)(refund_reservations v u _ _ _ _ _ sel (gas_refund_path v u ev Fr Move)))as Held.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj (conj StoredU Held)(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz29d1.

Module Qz29d2.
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
Import Qz22b0 Qz21b1 Qz20fd Qz234b Qz25d9 Qz2157 Qz22 Qz9ff Qz51 Qzc2c.
Import Qz21c5 Qz2344 Qz2342 Qz232b Qz28e0 Qz28e1 Qz234d Qz2316 Qz225a Qz232e Qz1f41 Qz21ae Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Import Qz29d1 Qz29b9 Qz29b1 Qz29a7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Definition deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_account_packet sel input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\packet_reservations en x bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(resident_account input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ exact(packet_after_frame en mid x _ _ _ _ _ sel eq_refl (packet_reservations_trans en e mid _ _ _ _ _ sel
(packet_reservations_frame en e _ _ _ _ _ sel eq_refl)
(launch_resident sel input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T)))). }
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(resident_getter_band input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition packet_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\packet_reservations s x bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks_packet input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
packet_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
packet_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account_packet sel input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Qz21ae.storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & (Sx & Rx0) & Keep & Rest & Done).
pose proof(conj Sx(packet_reservations_trans s en x _ _ _ _ _ sel
(packet_after_frame s w en _ _ _ _ _ sel eq_refl Res) Rx0))as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qz29d2.

Module Qz29d3.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd6b Qz1cc4 Qz234f Qz2357 Qz2356 Qzea5 Qz9ff Qz2041 Qzd6c Qz1d6a.
Import Qz21c5 Qz2344 Qz2342 Qz232b Qz22b0 Qz28e2 Qz2354 Qz21b1 Qz2316 Qz20fd Qz225a Qz232e Qz2358 Qz25d4 Qz1f41 Qz235b Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Import Qz18bb Qz29d2 Qz29a7 Qz29b1 Qz1a59 Qz261e Qz67b Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_packet sel ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
cache_prefix o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
preserves_reservations en z bs tx msg fence first ->packet_reservations en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run.
destruct Layout as(w & q & items & Work & _ & Placed & _ & Original & _).
destruct(live_cache_unique o ws item w q (proj1 Source)(proj1 Original))as(-> & ->).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower ws hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) Front Now Below Run Low Cap Sp)as(stop & Out).
intros Pass X RX;split;[exact(Pass X RX)|].
intros ptr len q Part _ High Cell0.
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound0).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Bound0 ptr len Part)as(_ & _ & Top).
apply(window_low _ _ _ _ _ _ Out);unfold contained_word in Cell0;lia.
Qed.
Theorem deploy_mark_packet sel (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
packet_reservations s t bs tx msg fence first sel.
Proof.
intros M RM Q A Run X RX.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ X b len).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof(join_reservations s bs tx msg fence first _ X RM RX)as Tables.
destruct(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len q I _ High Cell;apply(Keep msg);split;[unfold contained_word in Cell;lia|exists ptr,len;exact(conj(or_intror I) Cell)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition packet_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\packet_reservations s z bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision_packet input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
packet_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
packet_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & (Stored & Res0) & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\packet_reservations s u bs tx msg fence first sel /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Px & Band & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj (packet_after_frame s a b _ _ _ _ _ sel E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Pm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(packet_reservations_trans s m y _ _ _ _ _ sel Pm
(deploy_mark_packet sel m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write))as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La & Ra & Pa & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(packet_reservations_trans s a b _ _ _ _ _ sel Pa
(root_packet sel ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held))as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Pz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qz29d3.

Module Qz29d4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c2 Qz21c5 Qz22b1 Qz2437 Qz2345 Qz234a Qz21b1 Qz2316 Qz23f2 Qz20fd Qz225b Qz225a Qz232e Qz242d Qz1a59 Qz234b Qz25d9 Qz244c Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz13ce Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz1aa7 Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz162 Qz64.
Import Qz29af Qz29b9 Qz29a7 Qz67b.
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

Theorem packet_nonce_read sel input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1d.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\packet_reservations x u bs tx msg fence first sel /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run.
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
assert(HeldU:packet_reservations x u bs tx msg fence first sel).
{ refine(packet_reservations_trans x g u _ _ _ _ _ sel (packet_reservations_frame x g _ _ _ _ _ sel E) _).
refine(packet_reservations_trans g z u _ _ _ _ _ sel _ _).
2:{ intros X RX;split;[exact(Keep X RX)|].
intros ptr len q Part _ HighQ CellQ.
destruct RX as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
destruct(Fit ptr len Part)as(_ & _ & Bound).
apply(fresh_low _ _ _ _ Out);unfold contained_word in CellQ;lia. }
pose proof Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(launch_account_packet sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get (N.le_trans _ _ _ Time T) (proj1(proj1 Ix)) Floor addr Kp Kb Addr).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(launch_resident sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qz29d4.

Module Qz29d5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cc4 Qz22b1 Qz2578 Qz2565 Qz1f40 Qz21b1 Qz20fd Qz225a Qz242d Qz1f1f Qz1f41 Qz2608 Qz1f42 Qz2157 Qzd62 Qz3 Qz1eb6 Qz1 Qz1a85 Qz1bf Qze5 Qz1baa Qzd57 Qz17 Qzdfe Qz7e Qz1a3 Qz5 Qz1d Qz9ec.
Import Qz2279 Qz24c1 Qz2222.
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

Theorem launch_nonce_commit input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
relocation_step u t bs tx msg fence first.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q (proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Kind:separated_account_commit_key tx addr \/created_key u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct Kind as[SepKey|Created].
- exact(proj2(covered_account_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg SepKey Run)).
- exact(proj2(created_modify_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Created Run)).
Qed.
End Loss.
End Qz29d5.

Module Qz29d6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23ee Qz28e3 Qz2344 Qz2342 Qz28e0 Qz25f2.
Import Qz21e4 Qz239f Qz232b Qz28e9 Qz2565 Qz2566 Qz2437 Qz23ef Qz28eb Qz28ec Qz1d6f Qz225a Qz244e Qz242d Qz1a59 Qz1f41 Qz21ae Qzd62 Qzdb Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1181 Qz1d Qz9ec.
Import Qz29d3 Qz29a7 Qz29ab Qz29b1 Qz29d4 Qz29d5.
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

Variable sel:word 64->N->Prop.
Definition packet_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\packet_reservations s en bs tx msg fence first sel /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_packet start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
packet_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
packet_nonce_entry start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & End).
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
pose proof(refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path p en ev Fr G) Stored)as Storage.
pose proof(packet_reservations_trans s p en _ _ _ _ _ sel Res
(refund_reservations p en _ _ _ _ _ sel (gas_refund_path p en ev Fr G)))as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition packet_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\packet_reservations s after bs tx msg fence first sel /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_packet_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
packet_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
exists hit,packet_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Res & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(packet_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & Ry & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
pose proof(launch_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as Rel.
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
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
{ refine(packet_after_frame s t after _ _ _ _ _ sel E
(packet_reservations_trans s u t _ _ _ _ _ sel (packet_reservations_trans s en u _ _ _ _ _ sel Res Ry) _)).
intros X RX;destruct(Rel X RX)as(Rt & Fix0);split;[exact Rt|intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell)]. }
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1d6f.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qz29d6.

Module Qz29d7.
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
Import alignment.
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz23ef Qz28ed Qz244d Qz25f2 Qzdb Qz1 Qz437 Qz13cd Qz16f4 Qz46 Qz1c94 Qz400 Qzdfe Qz1181 Qz2db.
Import Qz29cd Qz29c7 Qz29ce Qz29d6 Qz29cf Qz29d0 Qz29d1 Qz29d2 Qz29d3 Qz29ab.
Import Qz21c5 Qz20b5 Qz2327 Qz2324 Qz235d Qz28e4 Qz28e5 Qz28e6 Qz1a44 Qz28e7 Qz21b3 Qz2316 Qz20fe Qz225a Qz21c1 Qz2447 Qz2430 Qz2322 Qz1f41 Qz21ae Qz2387 Qz1843 Qzd62 Qz3 Qz1cad Qz13ce Qz436 Qz1bf Qz2b2 Qze5 Qzd8a Qz473 Qz1ba9 Qzd57 Qz45b Qz1ad0 Qz1cab Qzf42 Qz191 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz64.
Import Qz242d.
Import Qz2388 Qz13a3 Qz2e3.
Import Qz2100 Qz25ef.
Import Qz29c6 Qz29a9 Qz29a7 Qz235f Qz45f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_writes_warm sel op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->creation_open_writes start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_write_case sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold creation_write_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit) Initial.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(launch_sender s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as SenderStep.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
pose proof(packet_reservations_trans s pre _ _ _ _ _ _ sel (proj2 Initial) SenderStep)as Wpost.
assert(Write:forall ev0 rec0 q,paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev0 rec0 (ev0+n2w 112)%w q ->
packet_reservations s q bs tx msg fence first sel ->
launch_write_effect s q bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros ev0 rec0 q ((_ & ((Data & _) & _)) & _) Res;split;[|exact Res].
intros ws item labels _ _ Rows Cache;exact(conj(proj1 Data labels Rows)(proj2 Data ws item kb Cache)). }
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(refund_launch_effect s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After (Write ev rec _ LivePost Wpost) Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(reach_alive_packet s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(reach_warm_packet s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Wpost Warm))as Alive.
destruct(reach_deploy_packet s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(refund_launch_effect s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After (Write ev rec _ Lv (proj2 Sv)) Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(reach_checks_packet s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(reach_collision_packet s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(reach_nonce_packet s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(reach_packet_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Wafter & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(refund_launch_effect s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After (conj Step Wafter) Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Ok:(destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Qz2222.relocation_step after y bs tx msg fence first) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y)).
{ destruct Ok as((Last & Rel) & Err);split;[split;[exact Last|]|exact Err].
refine(packet_reservations_trans s after y _ _ _ _ _ sel Wafter _).
intros X RX;destruct(Rel X RX)as(Ry & Words);split;[exact Ry|intros ptr len q Part _ H0 Cell;exact(Words ptr len Part H0 q Cell)]. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qz29d7.

Module Qz29d8.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz25bd Qz2819 Qz282d Qz21b3 Qz2097 Qz2845 Qz2833 Qz2834 Qz2831 Qz2830 Qz2063 Qz1a55 Qz2430 Qz1f41 Qz1f55 Qz3 Qz437 Qz160b Qz436 Qz1c5 Qz1c6 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz60f Qz10 Qz7e Qz84d Qz1a3 Qz5 Qz1d Qzc Qz9ec Qz1830 Qz5f.
Import Qzd62 Qz2068 Qz27f8 Qz2848.
Import Qz2ff Qz2849 Qz2877 Qzdfe Qz250.
Import Qz288f Qz28b6 Qz1979.
Import Qz291d Qz28b7 Qz20b5 Qz20fe.
Import Qz2727 Qz1c99 Qz2e3 Qz2061.
Import Qz2923 Qz2941 Qz291e Qz2944 Qz2965 Qz1c41 Qz2966 Qz276c Qz2942.
Import Qz2984 Qz29a0.
Import Qz29a2 Qz29a6 Qz22f6 Qz284f Qz1b68.
Import Qz2972.
Import Qz29a8 Qz29a9 Qz29aa Qz29b6 Qz2100 Qz1a44 Qz1ad0 Qz21ae Qz50 Qz1c2 Qz1bf Qzd8a Qz62f Qz4b Qz162.
Import ListNotations.
Import Qz29c3 Qz21b4.
Import Qz29c7 Qz29d7 Qz29cd Qz29cc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Head:=(separated_head start bs pl rows n bo arr tx log buf address msg fence first lo).

Definition switch_history (x:S):Prop:=
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x /\
readable_launcher bs tx msg fence first x /\guest_arenas x /\metered_head x /\
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation RH:=(read_head (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).

Lemma ordered_activation cut input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
storage_key_order bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->input_floor_before start pl ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->past_meter head cut ->
(exists depth,reflected_potential 1 head=Some depth) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->switch_history x) ->
activation_writes start head cut bs pl rows n bo arr tx log buf address msg fence first lo after_destruct_reads /\
boundary_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first after_destruct_reads head cut.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib OriginHead PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past (depth & Meter) Prior.
assert(Move:order_transition head cut switch_history).
{ intros a b Pr On Run Next Lt Va Vb Old.
destruct(source_work_total statement_steps frame_iteration(dec_clock a))as(j & W).
apply NNPP;intro Bad;apply Bad.
assert(Case:switch_writer after_destruct_reads (dec_clock a)b j).
{ destruct Va as(Ga & (Sep & Bank & Joint) & Ready & Arena & Fuel & Good & kb & Early & Key & Layout).
pose proof(ordered_pending bs pl rows n bo arr tx log buf address msg fence first lo start head a b j Mh B After Pr Sep Ready Good Run W Old Bad)as Pending.
destruct(frame_loop_enter a On)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Sep,Bank,Layout.
exact(order_routes input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M (declaration_base guestAst _ s0 D) U P Sys MainIter Time Sep Bank Fuel Joint SP Nib OriginHead (ex_intro _ driver Path) PL B After O BA Low KeyGap Early Ga Key Older Above Stop Ready Layout Old Bad Arena Good Run W
(proj2(proj2(proj1(proj2 Vb)))) Pending). }
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head a Pr))as Ma.
destruct(switch_launch (dec_clock a)b j Ma Run W Case)as[Finish|Launch].
- destruct Va as(Ga & Boundary & Ready & Arena & Fuel & ((_ & Active) & _) & _).
pose proof(proj1(proj2 Vb))as Target.
destruct(frame_loop_enter a On)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary,Target.
refine(finish_order input ctxt s0 k lower sys head a bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address b j
D M (declaration_base guestAst _ s0 D) Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Ga _ Boundary Ready _ Old Target Run Next Finish).
+ destruct Boundary as(_ & (ev & rec & tail & root & stack & ((E & _) & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl).
+ destruct Boundary as(_ & _ & Joint).
destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w0 & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia.
- destruct Va as(Ga & (Sep & Bank & Joint) & Ready & Arena & Fuel & Good & kb & Early & Key & Layout).
exact(proj1(ordered_all_launches start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys a b kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On Sep Bank Joint
Ga Ready Good Layout Arena Fuel Old Launch)). }
assert(AtCut:forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
clock y=cut ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
switch_writer after_destruct_reads (dec_clock x)y j ->Head y /\banked_buffer_head start y /\RH y).
{ intros x y j Pr On Run Next End W Case.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Lt:cut<clock x)by lia.
pose proof(ordered_history head cut switch_history depth Meter Prior Move x Pr On Lt)as Old.
pose proof(Prior x Pr On Lt)as Hist.
destruct Hist as(Gx & Boundary & Ready & Arena & Fuel & Logs & kb & _ & _ & Layout).
enough(All:reserved_full_head start y bs tx msg fence first /\ (forall e c older,current_chain y e c older ->tail_separated y older bs pl rows n bo arr tx log buf address msg fence first lo) /\banked_buffer_head start y /\RH y).
{ destruct All as(Sep & PostTail & Both);split;[exact(conj Sep(conj(read_packet_owned y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj2 Both)) PostTail))|exact Both]. }
destruct(classic(cleanup_step (dec_clock x)y j))as[Finish|Other].
2:{
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Mx.
destruct(switch_launch (dec_clock x)y j Mx Run W Case)as[Finish|Launch];[contradiction|].
pose proof(ordered_all_launches start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On
(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary)) Gx Ready Logs Layout Arena Fuel Old Launch)as History.
assert(Writes:forall ev rec tail,current_chain x ev rec tail ->
launch_writes bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail).
{ intros ev rec tail Chain.
refine(launch_write_sites bs pl rows n bo arr tx log buf address msg fence first lo start x y kb ev rec tail
Mx B After (proj1 Boundary) Chain Layout Logs Launch _).
intros pc b u en Site Fetch Call Same Kind.
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Pr)(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Fund:layout_funding start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Layout,Fund.
destruct(classic(w2n b=240 \/w2n b=245))as[Create|NotCreate].
{ pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl (proj2(proj2 Boundary)))as J.
pose proof(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as Ly.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hlog.
assert(Floor:w2n sponge_frontier<=w2n bs)by lia.
refine(creation_write_dispatch _ (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(orders_memory msg tx x en eq_refl (proj1(proj2 Gx))) (readable_same bs tx msg fence first x en eq_refl Ready)
Ly Hlog SP _).
refine(creation_writes_warm _ (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(launch_open_guard (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(creation_launch_writes input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After Ly Hlog _).
destruct(proj1(proj2 J))as(e & cr & aa & ak & Fr & Lo0 & Gap & Stack & _).
exists e,cr;exact(conj Fr(conj Lo0(conj Gap Stack))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Paid].
2:{ exact(paid_dispatch_writes _ (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap ltac:(tauto) Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl (proj2(proj2 Boundary)))
(orders_memory msg tx x en eq_refl (proj1(proj2 Gx))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs) SP). }
refine(quiet_dispatch_writes _ (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap Quiet Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl (proj2(proj2 Boundary)))
(orders_memory msg tx x en eq_refl (proj1(proj2 Gx))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) SP _).
pose proof(buffer_prefix_reached head y (prefix_next head x y Pr On Run))as Loop.
destruct(consumer_arenas (set_clock k s0) y frame_loop lower M (declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Path Loop)) ltac:(lia))
as(h & fp & sp & (Hp & _) & _ & Hi & _ & _ & _ & Al & _).
exists h;split;[change(heap_ptr_at(state_frame u)h);rewrite <-Same;exact Hp|exact(conj Al Hi)]. }
pose proof(bank_all_launches start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On
(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary)) Gx Ready Logs Layout Arena Fuel Run Launch)as(Origin & BankFn).
pose proof(launch_bank_step start x y lower M ltac:(rewrite Start;exact(declaration_base _ _ _ D)) U P ltac:(lia)
(proj1(proj1(proj1(proj1 Boundary)))) ltac:(lia)
(fun e r fs C=>let facts:=proj2 History e r fs C in conj (proj1 facts) (proj2(proj1(proj2 facts)))) Origin)as PlacedBank.
pose proof Arena as(hp & fp & sp & (Hp & _) & _).
destruct(launch_step bs pl rows n bo arr tx log buf address msg fence first lo start x y hp
Mx Hp (proj1(proj1 Boundary)) Launch History PlacedBank
(fun ev A Diff c r H Cr=>published_child_packet y c r (mapped_preserved _ _ _ _ Run Mx)
(proj2(Origin ev A Diff r Cr)c H)) Writes)as(Sep & Tail).
pose proof(launch_boundary_buffer start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
input ctxt s0 k lower sys cut x y kb D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order
Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs (proj1(proj1 Sep)) Launch)as Placed.
pose proof(BankFn PlacedBank Placed)as Bank.
split;[exact Sep|split;[exact Tail|split;[exact Bank|]]].
refine(launch_boundary_reads start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
input ctxt s0 k lower sys cut x y kb j D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order
Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs Sep Bank Run W Case _).
contradiction. }

assert(Small:w2n msg+176<=scratchStart).
{ destruct Boundary as(_ & _ & Joint).
destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w0 & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w G Pos Tick))as MainIter.
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Mx.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary |- *.
assert(Live:beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x).
{ destruct Logs as((_ & Active) & _).
destruct Boundary as(_ & (ev & rec & tail & root & stack & ((E & _) & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(finish_payload input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M (declaration_base guestAst _ s0 D) Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Old Run Next Finish)as Payload.
pose proof(finish_partition input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M (declaration_base guestAst _ s0 D) Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Old Payload Run Next Finish)as Partition.
assert(Full:packet_full_head (set_clock k s0) y).
{ refine(resume_cleanup (set_clock k s0) head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y lower j
M (declaration_base guestAst _ s0 D) U P ltac:(lia) Mx Gx Live Fit Small B After LogLow Older
(proj1(proj2 Boundary)) (proj1(proj1(proj1 Boundary))) Partition _ Run Next Finish).
exact(finish_credit_ready input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M (declaration_base guestAst _ s0 D) Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready). }
split.
- exact(finish_reservation input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M (declaration_base guestAst _ s0 D) Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Full Run Next Finish).
- split.
+ exact(finish_tail input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M (declaration_base guestAst _ s0 D) Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Full Run Next Finish).
+ exact(finish_reads input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M (declaration_base guestAst _ s0 D) Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready (proj1 Full) Small Run Next Finish). }
split.
2:{ refine(exact_reads bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first start sys head cut after_destruct_reads (proj1 M) Mh Sys Path _).
intros x y j Pr On Run Next End W Case;exact(proj2(proj2(AtCut x y j Pr On Run Next End W Case))). }
intros x y j Pr On Run Next End Gas Sep Bank W Cases.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Lt:cut<clock x)by lia.
pose proof(ordered_history head cut switch_history depth Meter Prior Move x Pr On Lt)as Old.
enough(Case:switch_writer after_destruct_reads (dec_clock x)y j).
{ destruct(AtCut x y j Pr On Run Next End W Case)as(H & K & _);exact(conj H K). }
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|[_ Conflict]])].
- now left.
- right;split;[exact NC|exists pc,b;tauto].
- exfalso;exact(ordered_no_conflict (dec_clock x)(ordered_frame x (dec_clock x) eq_refl Old) Conflict).
Qed.
End Switch.
End Qz29d8.

Module Qz29d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz21c9 Qz21df Qz1d Qzcdb Qz2a3 Qz60f Qz50 Qz7e Qz19d Qz1a3 Qz5 Qz3 Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1221 Qzd8a Qzdb Qzf0a Qz2014 Qz1a68 Qz113c Qzf0b.

Theorem beacon_seed_reads input ctxt s0 k b sys fin rv lower bs tx msg fence first owns head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
reached body sys driver head ->runtime_tables_owning head bs tx msg fence first owns ->
(forall ev,active_child head ev ->placed_frame_buffer head ev) ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
beacon_reads head bs tx msg /\(forall ev,active_child head ev ->child_message_links head ev msg).
Proof.
intros D start Beacon System Frame U P Exec Cut At Group Buf Slot.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(beacon_tables_at_entry input ctxt s0 k b sys lower D Beacon System Frame Time U P)
as(bo & arr & pl & rows & n & bs1 & _ & _ & Run).
destruct(Run fin rv Exec Cut)
as(after & last & ev & m & before & returned & out & tx1 & log & builder & f & tab & _ & Site & Child & Branch & Inc).
destruct Branch as(launch & en & mid & r & h & done_ & ret & target & Path & _ & _ & _ & _ & _ & _ & _ & _ & Head & _ & _ & _ & _ & Ix & (rec & acc & store & Fr & Low & Gap & Stack & Linked) & _ & _ & _ & Ptr & _).
assert(h=head)by exact(unique_system_driver sys h head (path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Beacon System))
(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Head)) At);subst h.
pose proof(proj1 Stack)as Active.
rewrite (Slot ev Active) in Ptr;injection Ptr as <-.
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof Linked as((hp' & old' & fresh' & warm' & _ & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _) & _ & Links).
rewrite Bs in Bs';injection Bs' as <-;rewrite Ts in Ts';injection Ts' as <-.
split.
- apply(joint_to_reads head bs pl rows n bo arr tx log builder msg f tab).
split;[exact Ix|split].
+ exists ev,rec,acc,store;exact(conj Fr(conj Low(conj Gap(conj Stack Linked)))).
+ exists ev,rec;exact(conj Fr(conj Gap(conj Stack(Buf ev Active)))).
- intros c E;unfold active_child in E,Active;rewrite Active in E;now injection E as <-.
Qed.
End Qz29d9.

Module Qz29da.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15b4 Qz14f7 Qz1551 Qzd6b Qzd68 Qzd77 Qz1562 Qzec7 Qzd62 Qzd8e Qz322 Qz15af Qzec9 Qzaf0 Qz15b5 Qz1143 Qz60f Qz2a0 Qz29d Qz9ff Qz5f5 Qz4b9 Qzdb Qz2a3 Qz1 Qz46 Qz941 Qz4b Qzd8a Qz1a3 Qz50 Qz5 Qz3 Qz19d Qz7e Qz17 Qz1d.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz26d0 Qz26d1 Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of ReturningSystemCatalogDriver. *)

Import Qz67b Qze7a Qz4c6 Qz157e.
(* Re-exports the transaction-record keep of the Publish step. *)
Import Qz26e1 Qz1937 Qz1935 Qz194a Qz194b Qz15af Qz191 Qz2c8 Qz469 Qz2a0 Qz3b5 Qz2a3 Qz322 Qz46 Qze5.
(* The snapshot and continuation store between the prepared entry and the launch tail keep every word below scratchStart. *)
Lemma prepared_launch_heap {F}(post launch:state 64 F) rec:
code post=guest_table ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+24<dimword 64 ->
caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
forall a,w2n a<scratchStart ->memory launch a=memory post a.
Proof.
intros C Cur Low Room Path.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data);destruct(snapshot_effect _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply frame_slot_offset;lia).
intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia.
Qed.
(* The exception exit of the recipient preparation, which distinguishes the Ready case from the driver case. *)


Import Qz194f Qz1760 Qze9c Qz1733 Qz16f9 Qzd57 Qz1940 Qz1c8.
Lemma system_bs_before_log input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->lower<=clock sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n log.
Proof.
intros D start Out Site Time U P Prior Geo J.
pose proof(prior_withdrawal_catalog_pair_base _ _ _ _ _ _ _ _ Prior)as((Bs & _) & _).
destruct(sys_journal_premises input ctxt s0 k sys lower bs tx D(reached_trans _ _ _ _ _ _ Out Site)Time U P Bs(system_builder_storage_key _ _ _ _ _ _ Geo))
as(log' & bo' & B80 & _ & _ & G).
destruct(G _ sys(reached_root _ _))as(J' & _).
rewrite J in J';injection J' as ->;exact B80.
Qed.
End Qz29da.

Module Qz29db.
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
Definition ext_lookup_mark(p:prog 64):=match p with DecCall _ _ f _ (DecCall _ _ g _ _)=>bool_decide(f=strlit "get_account" /\g=strlit "get_code")|_=>false end.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Local Abbreviation sys_body := (function_body guestFn_process_unchecked_system_transaction).
Definition system_fresh_head(p:prog 64):=match p with Seq (panLang.Call _ f []) (DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx" /\g=strlit "ext_code_of")|_=>false end.
Example system_after_record:
forallb(cut_entry alloc_output_mark system_fresh_head before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark system_fresh_head before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark system_fresh_head before_block_output sys_body=false /\
forallb(excluded_entry system_fresh_head Qz5da.writer_family)(functions guestAst)=true /\
excludes_site system_fresh_head Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry system_fresh_head clear_family)(functions guestAst)=true /\excludes_site system_fresh_head clear_family clear_output=true /\
system_fresh_head output_init=false /\system_fresh_head(Seq clear_output output_tail)=false /\system_fresh_head sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz634 Qz10eb Qz1a3.
Example ext_floor_checks:forallb(excluded_entry ext_lookup_mark Qz5da.writer_family)(functions guestAst)=true /\output_tail_floor_check sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz29db.

Module Qz29dc.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Qzcff Qz996 Qz1443 Qz1433 Qzd63 Qz162 Qz60f Qz9c4 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e.
Import Qzd62 Qz1599 Qz67b.
Open Scope N_scope.
Local Opaque evaluate.

Theorem fresh_indexed_keeps_catalog_cells {F}(start s t:state 64 F) lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock s ->indexed_block_tables s bs pl rows n bo arr ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & _ & _ & _ & _ & Keep).
destruct I as(hp & log & buf & items & r & H' & _ & _ & _ & _ & _ & _ & _ & _ & Ranges & _).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
assert(Pl:buffer_block_regions bs pl rows n log bo arr buf pl 64)by(right;left;auto).
assert(Bo:buffer_block_regions bs pl rows n log bo arr buf bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Ranges _ _ Pl)as PFit;pose proof(Ranges _ _ Bo)as BFit;pose proof(w2n_lt base).
eapply (early_catalog_fields_from_region_frame s t bs pl rows n log bo arr buf (buf+n2w 64)%w);try lia.
intros b len a Region [Low High];destruct(Ranges _ _ Region)as(L & _ & E);apply Keep;lia.
Qed.
End Qz29dc.

Module Qz29dd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1565 Qz156a Qz1567 Qz14f7 Qz154e Qzd6a Qzd62 Qz1113 Qzd05 Qz9b6 Qz996 Qze61 Qzc2c Qz156b Qz156c Qz7 Qz436 Qz29d Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz22 Qz437 Qz147d Qzdfe Qz99a Qz9b7.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz159e Qz29dc Qz1599 Qzcdb Qzd63 Qzd64 Qz67b Qz4b.
Import Qz162.
Theorem system_catalog_cells_after_external_code input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last hp,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
heap_ptr_at ready hp /\w2n hp<=w2n heap_limit /\forall a,system_early_catalog_cells pl bo a ->w2n a+8<=w2n hp /\memory ready a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_transaction_catalog_after_fresh start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(ext_site,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys ext_site mid)in Mid.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv (proj1 Mm) Rest)as(target & Target).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:has_word ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz1d.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
assert(TimeSys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx & hp & key & j & owner & tab & _ & _ & _ & _ & _ & StartLog & LogEnd & BoEnd & _).
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_ & _ & _ & h0 & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
pose proof(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))as EntryCat.
destruct(output_active_catalog_ext_code bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev D Out (reached_trans _ _ _ _ _ _ Site Visit) EntryCat
Bound ltac:(lia) Lo ltac:(lia) Addr U P Call PostTime)as(PostTables & _).
destruct PostTables as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Ranges).
exists ready,last,h;split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|split;[exact Hp|split;[exact High|]]]]]].
intros a Field;split.
{ pose proof(proj1 S)as(_ & _ & PE & _);pose proof(proj1(proj2 S))as(ix & hp & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & BE & _).
pose proof(w2n_lt bs);pose proof(w2n_lt arr).
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf) tx a ltac:(lia) ltac:(lia) Field)as(base & len & R & [LowCell HighCell]).
destruct(Ranges _ _ (or_introl R))as(_ & _ & E);lia. }
change(memory post a=memory sys a).
transitivity(memory mid a).
- exact(ext_code_keeps_catalog_cells input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev
D Beacon Local Out Site Visit Origin Addr S (proj1 EntryCat)(proj2 EntryCat) CellFit BufFit ltac:(lia) Bound Lo ltac:(lia) U P Call PostTime a Field).
- exact(fresh_indexed_keeps_catalog_cells start sys mid lower bs pl rows n bo arr M Base FreshSite U P TimeSys (proj1(proj2(proj2 S))) Fresh a Field).
Qed.
End Qz29dd.

Module Qz29de.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156e Qz156a Qz14f7 Qz154e Qz1557 Qzd6a Qzd62 Qzd6b Qzd67 Qz13e7 Qzdfe Qz147d Qz29d Qz99a Qze68 Qze69 Qze6b Qze6c Qz516 Qz9b6 Qz4d1 Qz4be Qz1c8 Qz797 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz22 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz162 Qz437 Qz436 Qz1551 Qz183 Qzdb Qz10f1 Qzce4 Qz4bf Qz1136.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Example system_constructor_catalog_globals:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz29dd Qz1599 Qzcdb.
Theorem system_catalog_cells_at_wrapper input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg,reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\forall a,system_early_catalog_cells pl bo a ->
w2n a+8<=w2n msg /\memory wrapper a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(system_catalog_cells_after_external_code input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Out Site U P Cut Run S CellFit)as(ready & extlast & h & Ready & Ext & Exit & Cl & Ptr & High & Cells).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
destruct(environment_memory_at_wrapper sys ready wrapper h Ms (path_mapped _ _ _ _ Ms Ready) Ptr High Ready Route)
as(msg & Name & Low & _ & Keep).
exists wrapper,last,msg;split;[exact(reached_trans _ _ _ _ _ _ Ready(route_reaches _ _ _ _ _ Route))|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Name|]]].
intros a Field;destruct(Cells a Field)as(Fit & Eq);split;[lia|now rewrite Keep by lia].
Qed.
End Qz29de.

Module Qz29df.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz29de Qz1599 Qzcdb Qz1559 Qz155a Qz3a4.
Theorem system_catalog_cells_at_process input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg before last packet,reached body sys process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\has_word process(strlit "msg")msg /\
forall a,system_early_catalog_cells pl bo a ->w2n a+8<=w2n msg /\memory process a=memory sys a /\memory before a=memory mid a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(system_catalog_cells_at_wrapper input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon PlLocal Out Site U P Cut Run S CellFit)
as(call & end_ & msg & CallSite & Wrap & Frame & Clock & Msg & Cells).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
assert(Time:lower<=clock call)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
destruct(ordinary_wrapper_result_path wrapper returned msg ptr packet (proj1 Mw) Message Region Field Lo R)
as(process & mid & frame & result & z & stop & Process & Body & ResultAt & PostFrame & OP & Results & Final & Name & Room & Prefix & Fit & _).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
eexists process,mid,frame,msg,_,last,packet.
split;[exact(reached_trans _ _ _ _ _ _ E Process)|split;[exact Body|split;[exact Next|split;[reflexivity|split;[exact Remaining|]]]]].
split;[now rewrite Frame|split;[lia|split;[exact Name|]]].
intros a Cell;destruct(Cells a Cell)as(Low & Eq).
split;[exact Low|split].
- destruct Prefix as[_ _ _ _ _ _ _ _ Keep];rewrite Keep by lia;exact Eq.
- change(memory(state_frame returned)a=memory mid a);rewrite Final.
change(memory z a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros off Small Same;subst a;rewrite frame_slot_offset in Low by(pose proof(w2n_lt stop);lia);lia. }
rewrite(frame_results_avoid result z packet a (ValWord packet)(path_code _ wrapper (proj1 Mw) _ _ ResultAt) OP Away Results).
change(memory(state_frame result)a=memory(state_frame mid)a);now rewrite PostFrame.
Qed.
End Qz29df.

Module Qz29e0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz29de Qz1599 Qzcdb Qz1559 Qz155a Qz3a4.
Import Qz29df Qz158d.
Theorem system_catalog_cells_before_merge input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys system_incorporate_then_mark before ->
(forall process mid frame msg,reached body sys process_body process ->
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) ->
has_word process(strlit "msg")msg ->
forall a,system_early_catalog_cells pl bo a ->w2n a+8<=w2n msg ->memory mid a=memory process a) ->
forall a,system_early_catalog_cells pl bo a ->memory before a=memory sys a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit At Process a Field.
destruct(system_catalog_cells_at_process input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv
D Beacon PlLocal Out Site U P Cut Run S CellFit)
as(entry & mid & frame & msg & prior & last & packet & Entry & E & Seen & _ & _ & _ & _ & Name & Cells).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
destruct incorporate_once_checks as(Closed & Scopes & Body).
assert(prior=before)by(exact(ProofBatch0070.Qz158d.unique_incorporation_site system_incorporate_site system_incorporate_then_mark sys prior before Closed Scopes Body eq_refl (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))) Seen At));subst prior.
destruct(Cells a Field)as(Fit & In & Returned).
rewrite Returned,(Process entry mid frame msg Entry E Name a Field Fit);exact In.
Qed.
End Qz29e0.

Module Qz29e1.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz7e Qz17 Qz14f Qz3d2 Qz131 Qza4 Qz17e Qz5f3 Qz3c Qz4b Qz63 Qz46 Qz7f Qz8c Qz1b Qz4c Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz633 Qz2f9.
Theorem system_retention_preserves_allocated_word {F}(s t:state 64 F) out hp:
mapped s ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n out+96<=w2n hp ->w2n hp<=scratchStart ->
evaluate(system_return_copy,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Out Heap Before High Run a Earlier Away.
rewrite retention_checked,evaluate_eqn in Run;cbn [evaluate_body eval] in Run.
destruct(eval s retention_len) as [[[len]| | ]|] eqn:Len;try discriminate Run.
cbn [ValWord] in Run;destruct(negb _) eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. }
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Alloc & Rest & ->).
pose proof(proj1 M) as Code.
rewrite Code in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as (bytes & _ & Arg & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as CZ.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z bytes val Code Arg Alloc)
as (dst & H & Fits & Bound & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst)) in H;rewrite Heap in H;injection H as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (mid & Copy & Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Alloc);exact M. }
assert(Dst:eval copy_start retention_dst=Some(ValWord hp)).
{ unfold copy_start;cbn [retention_dst eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start retention_len=Some(ValWord len)).
{ unfold copy_start;cbn [retention_len eval lookup_kvar set_var set_locals locals] in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(completed_copy_discard retention_dst _ retention_len copy_start mid hp len Mcopy Dst Ln High Copy)
as (Outside & Loc).
assert(OutM:has_word mid(strlit "out")out).
{ unfold has_word;rewrite Loc;unfold copy_start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(retention_output 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold retention_output;exact(increment_eval mid _ _ (n2w 40) OutM). }
assert(Value:eval mid retention_dst=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(stored_word _ _ _ _ _ _ OutAt Value Store) as (_ & _ & Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
change(memory u a=memory s a);rewrite Other.
- rewrite Outside;[exact(f_equal(fun m=>m a)Mem)|left;lia].
- congruence.
Qed.
End Qz29e1.

Module Qz29e2.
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

Import Qz46 Qz639 Qz29e1.

Import Qz2b8 Qz183e Qz45f Qz2f4 Qz3c Qzfe3 Qz1b.
Lemma system_release_pair_memory {F} (s t:state 64 F) r a:
code s=guest_table ->evaluate(system_frame_pair,s)=(r,t) ->memory t a=memory s a.
Proof.
intros C Run;refine(run_memory_cell system_frame_pair s a C _ (system_frame_pair,s)(reached_root _ _) eq_refl r t Run).
split;intros;exfalso;match goal with H:reached system_frame_pair s ?q ?st |- _ =>
pose proof(excluded_reach _ _ (proj1 settlement_release_writes) system_frame_pair s q st C
(eq_refl:excludes_site memory_store_site release_callees system_frame_pair=true) H)as Bad;discriminate Bad end.
Qed.
Theorem system_copy_and_release_allocated_words {F} (start before finish:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_copy_then_pair before ->lower<=clock finish ->
evaluate(system_copy_then_pair,before)=(None,finish) ->
exists out floor,has_word before(strlit "out")out /\ FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord floor) /\w2n out+96<=w2n floor /\
forall a,w2n a+8<=w2n floor ->a<>(out+n2w 40)%w ->memory finish a=memory before a.
Proof.
intros M B Earlier Saved ParentAt Bound Run;pose proof(proj1 M)as C.
rewrite system_copy_pair_shape in Run;destruct(seq_done _ _ _ _ Run)as(s & Copy & Release).
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseTime.
assert(CopyAt:reached Qz1d.entry_call start system_return_copy before).
{ rewrite system_copy_pair_shape in ParentAt;eapply reached_child;[exact ParentAt|apply seq_left_run]. }
destruct(output_trace_reached Qz1d.entry_call start C eq_refl eq_refl _ _ ParentAt) as (flag & Check & Trace).
destruct(Trace(system_parent_tracks_output flag Check)) as(out & entry & returned & tail & caller & Out & Entry & Return & Time & Code & Global & Conditions & Tail).
pose proof(evaluate_clock _ _ _ _ Copy) as ClockCopy.
pose proof(message_wrapper_consumes_clock _ _ _ Return) as ClockWrapper.
destruct(message_entry_arenas start entry lower M B Earlier Saved Entry ltac:(lia))
as (hp & fp & sp & (Heap & _) & _ & High & _).
pose proof(message_buffer_allocated entry returned (ValWord out) (path_code _ _ C _ _ Entry) Return) as (base & Same & Hp & _).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:pointer_property(above_floor(w2n out+96))caller).
{ unfold pointer_property;rewrite Global.
exact(returned_message_heap_floor entry returned out (path_code _ _ C _ _ Entry) Heap High Return). }
assert(TailCopy:reached tail caller system_return_copy before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(output_caller_floor tail caller before system_return_copy (w2n out+96) Code Conditions Init TailCopy (proj1 output_retention_observer_checked))
as (floor & AtFloor & Lower & Upper).
exists out,floor;split;[exact Out|split;[exact AtFloor|split;[exact Lower|intros a Older Away]]].
rewrite(system_release_pair_memory s finish None a ltac:(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact(path_code _ _ C _ _ CopyAt)) Release).
exact(system_retention_preserves_allocated_word before s out floor (path_mapped _ _ _ _ M CopyAt) Out AtFloor Lower Upper Copy a Older Away).
Qed.
End Qz29e2.

Module Qz29e3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz17 Qz1 Qz7e Qz19d Qz31f Qz31a Qz5db Qz5d9 Qz5dc Qz2f4 Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz3a5 Qz4b8 Qz630 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5f2 Qz60f Qz1d Qzdb Qz2ff.
Import Qz634 Qz46.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz639 Qz29e1.

Import Qz2b8 Qz183e Qz45f Qz2f4 Qz3c Qzfe3 Qz1b.
Import Qz29e2 Qz9d8 Qz5f4 Qz49 Qz131 Qz47b Qz359 Qz885 Qz2a0 Qz60 Qz9ff Qz1a3.
Import Qz162 Qz46.
Theorem system_mark_return_allocated_word {F} (start s t:state 64 F) lower out a ret:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->has_word s(strlit "out")out ->
(forall hp,heap_ptr_at s hp ->w2n out+96<=w2n hp ->w2n a+8<=w2n hp) ->(forall hp:word 64,w2n out+96<=w2n hp ->a<>(out+n2w 40)%w) -> lower<=clock t ->
evaluate(system_mark_dec,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Away Time Run.
pose proof Run as Initial;rewrite system_mark_definition in At,Run.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At Run)as(mark & last & MarkRead & GuardSeq & Body & Mem).
rewrite Mem;destruct system_guard_sequence as(q & Q);rewrite Q in GuardSeq,Body.
destruct(returning_sequence _ _ _ _ _ (eq_refl:falls_through system_mark_guard=true) Body)as(mid & Guard & Done).
pose proof(return_state _ _ _ _ Done)as ->;change(memory mid a=memory s a).
assert(GuardAt:reached Qz1d.entry_call start system_mark_guard (set_var(strlit "system_mark")mark s))
by(eapply reached_child;[exact GuardSeq|apply seq_left_run]).
destruct system_guard_definition as(g & G);rewrite G in GuardAt,Guard.
destruct(if_or_skip _ _ _ _ Guard)as[(w & E & NZ & Take)| ->];[|reflexivity].
pose proof(branch_run g system_len_dec panLang.Skip _ w E)as Edge.
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|reflexivity]).
rewrite Z in Edge.
pose proof(reached_child _ _ _ _ _ _ GuardAt Edge)as LenAt;rewrite system_len_definition in LenAt,Take.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ LenAt Take)as(v & finish & _ & Pair & Copy & ->).
lazymatch type of Copy with evaluate(_,?before)=_=>set(cut:=before)in * end.
assert(Floor:lower<=clock finish).
{ destruct(Qz49.returned_decl _ _ _ _ _ _ _ Run)as(m & end_ & Ev & R & Eq).
rewrite MarkRead in Ev;injection Ev as <-. rewrite Q in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite <-G in Guard;rewrite Guard in R.
pose proof(return_state _ _ _ _ R)as End;rewrite Eq,End in Time;exact Time. }
destruct(system_copy_and_release_allocated_words start cut finish lower M B U P Pair Floor Copy)as(ptr & hp & Name & H & Fit & Kept).
assert(Ptr:has_word cut(strlit "out")out)by(unfold cut,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
unfold has_word in Name,Ptr;rewrite Ptr in Name;injection Name as <-;apply Kept;[exact(Older hp H Fit)|exact(Away hp Fit)].
Qed.
Theorem system_mark_return_preserves_earlier {F} (start s t:state 64 F) lower out a ret:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->has_word s(strlit "out")out ->
w2n a+8<=w2n out -> lower<=clock t ->
evaluate(system_mark_dec,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Time Run.
apply(system_mark_return_allocated_word start s t lower out a ret M B U P At Out);try assumption.
- intros;lia.
- intros hp Fit Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz29e3.

Module Qz29e4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5f4 Qz29e3 Qz436 Qzc77 Qz43d Qz319 Qz1ad Qz31f Qz31a Qz60f Qz2f5 Qz942 Qz13e7 Qz1 Qz162 Qz4b Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition system_mark_functions :=
Eval vm_compute in call_closure 5000 []
(map strlit["alloc";"memcpy";"scratch_release";"frame_mem_release"]).
Definition system_mark_function f :=
existsb(fun name=>bool_decide(name=f))system_mark_functions.
Definition system_mark_preserved_keys :=
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].

Example system_mark_global_checks :
forallb(fun k=>keeps_key k system_mark_function system_mark_dec &&
forallb(Qz2f5.entry_ok k system_mark_function)(functions guestAst))
system_mark_preserved_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_mark_allocated_footprint {F}(start s t:state 64 F)lower out hp ret:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")out ->heap_ptr_at s hp ->valid_heap_mark hp ->
evaluate(system_mark_dec,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k system_mark_preserved_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a).
Proof.
intros M Base Releases Pairs At Out Ptr Valid Run Cut.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(returning_marked_heap_floor system_mark_dec s t (w2n hp) ret Code
eq_refl eq_refl eq_refl (ex_intro _ hp(conj Ptr(conj(N.le_refl _) (proj1(proj2 Valid))))) Run)
as(top & Top & Grow).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)
(system_mark_dec,s) At eq_refl _ _ Run Logic.I (N.le_0_l _) (ex_intro _ hp(conj Ptr Valid)))
as(ptr & H & _ & _ & Align).
unfold heap_ptr_at in Top;rewrite Top in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[exact Top|split;[exact Align|split;[exact Grow|split;[exact Dom|split;[exact Byte|split]]]]].
- intros k In.
pose proof((proj1(forallb_forall _ _))system_mark_global_checks k In)as Checks.
apply Bool.andb_true_iff in Checks as (Body & Callees).
exact(run_keeps_key _ _ Callees (system_mark_dec,s) Code Body _ _ Run).
- intros a Older Away.
refine(system_mark_return_allocated_word start s t lower out a ret M Base Releases Pairs At Out _ _ Cut Run).
+ intros stop Hstop _;unfold heap_ptr_at in Hstop,Ptr;rewrite Ptr in Hstop;injection Hstop as <-;exact Older.
+ intros;exact Away.
Qed.
End Qz29e4.

Module Qz29e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14e9 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qz14be Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qz183 Qz436 Qz9f7 Qz39b Qz9f2 Qz6b5 Qzd24 Qzd57 Qzd54 Qzdb Qz46 Qzdfe.
Import panLang.
Import Qz29e4 Qz5f4 Qz43d Qzc77 Qz1ad Qz40a Qz1a3 Qz7e Qz19d Qz162 Qz46.
Example mark_keeps_bo:
keeps_key(strlit "bo")system_mark_function system_mark_dec=true /\
forallb(Qz2f5.entry_ok(strlit "bo")system_mark_function)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_mark_keeps_early_fields {F}(start s t:state 64 F)lower out hp ret bo arr idx bs pl rows n:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start system_mark_dec s ->
has_word s(strlit "out")out ->heap_ptr_at s hp ->valid_heap_mark hp ->
w2n out+48<=w2n hp ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
block_payload_words s pl rows n bs ->output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] ->
evaluate(system_mark_dec,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
block_payload_words t pl rows n bs /\output_fields t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros M B U P Site Out H Valid Room Earlier BsEnd
(Bs & PlLow & PlEnd & Rlo & Rend & Row & Count) (Bo & BoEnd & _ & Fields) Run Cut.
destruct(system_mark_allocated_footprint start s t lower out hp ret M B U P Site Out H Valid Run Cut)
as(top & Top & Al & Range & Dom & Byte & Names & Keep).
assert(Word:forall (ptr:word 64) off,w2n ptr+off+8<=w2n out ->
gas_cell t ptr off=gas_cell s ptr off).
{ intros ptr off Lo;unfold gas_cell;apply Keep.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
split.
- split;[rewrite Names by(now left);exact Bs|];repeat split;try assumption;rewrite Word by lia;assumption.
- split;[rewrite(run_keeps_key _ _ (proj2 mark_keeps_bo)(system_mark_dec,s)(path_code _ _ (proj1 M) _ _ Site)(proj1 mark_keeps_bo)_ _ Run);exact Bo|].
split;[exact BoEnd|split;[exists top;split;[exact Top|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & D & Value);split;[exact Fit|split;[now rewrite Dom|]].
change(gas_cell t bo off=panSem.Word v);rewrite Word by lia;exact Value.
Qed.
End Qz29e5.

Module Qz29e6.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553.
Theorem packet_frame_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top msg fence first owns packet bytes:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->ceiling<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow Tables Own Packet Ceiling Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(heap_ptr_at s hh)in Hh;unfold heap_ptr_at in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->reusable_instance_ready s hp r /\apart_from owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_introl I))))|apply(proj1(Full r(in_or_app _ _ _ (or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))|apply(proj1(Full r(in_or_app _ _ _ (or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(proj1 Reads b len Piece);apply Write;[lia|left;lia]. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(proj2 Reads index Name (conj Base(conj W(conj Wide Live))) b len Seg);destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|left;lia]. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qz29e6.

Module Qz29e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14e9 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qz14be Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qz183 Qz436 Qz9f7 Qz39b Qz9f2 Qz6b5 Qzd24 Qzd57 Qzd54 Qzdb Qz46 Qzdfe.
Import panLang.
Import Qz29e4 Qz5f4 Qz43d Qzc77 Qz1ad Qz40a Qz1a3 Qz7e Qz19d Qz162 Qz46.
Import Qz18ba Qz18b9 Qz29e5 Qz156d Qzced Qz1550 Qz6b7 Qz1597.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz29e6 Qz1553 Qzf0b Qz1552 Qz15bb Qz29e4 Qzd68 Qzd6b.
Import Qz1554.
Import Qz9ff.
Theorem timed_mark_reusable_prior_catalog input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
reached Qz1d.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys system_mark_dec mark ->evaluate(system_mark_dec,mark)=(Some(panSem.Return rv),last) ->
state_frame fin=state_frame last ->system_builder_geometry sys bs tx arr buf floor ->
journal_output_state sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
has_word mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
block_payload_words mark pl rows n bs ->output_fields mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
runtime_tables_owning mark bs tx msg fence first owns ->runtime_catalog_apart_from_packet mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
prior_withdrawal_catalog fin bo arr pl rows n bs cell.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0 & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as <-.
pose proof Read as(_ & _ & Sponge & _).
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(system_mark_keeps_early_fields start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay & OutF).
destruct(system_mark_allocated_footprint start mark last lower out hp rv M Base U P Site Out H Valid Done CutLast)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n out \/w2n out+(w2n stop-w2n out)<=w2n a) ->memory last a=memory mark a).
{ intros a Small Away;apply Write;[exact Small|intros ->;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(reserved_tables_across_packet mark last bs tx msg fence first hp top owns out _ Tables H Top AlTop Span Msg Own
(Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl)))Dom Byte Same)as Tlast.
pose proof(separated_packet_frame_keeps_runtime_catalog mark last bs pl rows n bo arr tx log buf cell directory floor hp top msg fence first owns out _ (path_mapped _ _ _ _ M Site)
Catalog H Top (proj1 Span)Tables Own Msg (Names _(or_intror(or_intror(or_introl eq_refl))))(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Dom Byte Same)as C.
pose proof(runtime_tables_with_packet last bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first out stop Tlast)as G.
destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Sys (reached_root _ _))as(b & B & Key).
rewrite Bs in B;injection B as <-.
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Code.
assert(Mlast:mapped last).
{ destruct(evaluate_invariants _ _ _ _ Done)as(DomLast & _ & _ & _ & _ & _ & CodeLast & _).
pose proof(path_mapped _ _ _ _ M Site)as Mmark;split;[rewrite CodeLast;exact(proj1 Mmark)|rewrite DomLast;exact(proj2 Mmark)]. }
apply(prior_withdrawal_catalog_frame last fin bo arr pl rows n bs cell Mlast Frame).
refine(reusable_system_catalog_after_return sys last bs pl rows n bo arr tx log buf cell directory floor oldidx idx (w2n top)msg fence first Geo Journal Key Bs Log _ OutF Pay G C).
intros key0 Member;change(FLOOKUP(globals(state_frame last))key0=FLOOKUP(globals sys)key0).
rewrite <-Frame;exact(system_return_catalog_keys sys fin rv Code Run key0 Member).
Qed.
End Qz29e7.

Module Qz29e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14e9 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qz14be Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qz183 Qz436 Qz9f7 Qz39b Qz9f2 Qz6b5 Qzd24 Qzd57 Qzd54 Qzdb Qz46 Qzdfe.
Import panLang.
Import Qz29e4 Qz5f4 Qz43d Qzc77 Qz1ad Qz40a Qz1a3 Qz7e Qz19d Qz162 Qz46.
Import Qz18ba Qz18b9 Qz29e5 Qz156d Qzced Qz1550 Qz6b7 Qz1597.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz29e6 Qz1553 Qzf0b Qz1552 Qz15bb Qz29e4 Qzd68 Qzd6b.
Import Qz1554.
Import Qz9ff.
Import Qz29e7 Qzdb.
Theorem timed_mark_catalog_and_count input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
reached Qz1d.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys system_mark_dec mark ->evaluate(system_mark_dec,mark)=(Some(panSem.Return rv),last) ->
state_frame fin=state_frame last ->system_builder_geometry sys bs tx arr buf floor ->
journal_output_state sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
has_word mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
block_payload_words mark pl rows n bs ->output_fields mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
runtime_tables_owning mark bs tx msg fence first owns ->runtime_catalog_apart_from_packet mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
prior_withdrawal_catalog fin bo arr pl rows n bs cell /\gas_cell fin bo 64=panSem.Word idx.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0 & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as <-.
pose proof Read as(_ & _ & Sponge & _).
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(system_mark_keeps_early_fields start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay & OutF).
split.
- exact(timed_mark_reusable_prior_catalog input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower
D U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext Tables Catalog).
- destruct OutF as(_ & _ & _ & ReadFields).
destruct(ReadFields 64 idx (or_intror(or_introl eq_refl)))as(_ & _ & Count).
unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory fin=memory last);exact Count.
Qed.
End Qz29e8.

Module Qz29e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14e9 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qz14be Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda.
Import Qz183 Qz436 Qz9f7 Qz39b Qz9f2 Qz6b5 Qzd24 Qzd57 Qzd54 Qzdb Qz46 Qzdfe.
Import Qz6b7.
Import Qz1597 Qz1598 Qz156d.
Import Qzcef Qzfd7 Qz99a Qz7e Qz50 Qz5f5 Qz40a Qz162 Qz1c8.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1599 Qzf0b.
Theorem recover_runtime_early_fields {F}(en mark:state 64 F)bs pl rows n bo arr tx buf floor oldidx msg fence first owns:
code en=guest_table ->reached body en Qz5f4.system_mark_dec mark ->
system_builder_geometry en bs tx arr buf floor ->
runtime_tables_owning mark bs tx msg fence first owns ->
block_payload_words en pl rows n bs ->journal_output_state en bo arr oldidx ->
(forall a,system_early_catalog_cells pl bo a ->memory mark a=memory en a) ->
block_payload_words mark pl rows n bs /\output_fields mark bo(w2n arr+128)[(56,arr);(64,oldidx)].
Proof.
intros C At [Buf Order K End Al High Floor]
(hp & old & fresh & warm & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bmark & _)
(Bs & P & PE & R & RE & Row & Count) (h & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _) Keep.
split.
- split;[exact Bmark|];repeat split;try assumption;unfold gas_cell;rewrite Keep by(unfold system_early_catalog_cells;cbn[List.In];tauto);assumption.
- destruct Out as(Bo & Bound & _ & Fields).
assert(Bname:FLOOKUP(globals mark)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ exact(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) At)). }
split;[now rewrite Bname|split;[exact Bound|split;[exists hp;split;[exact H|lia]|]]].
intros off v I;destruct(Fields off v I)as(Fit & Dom & Read);split;[exact Fit|split;[now rewrite(reached_domain _ _ _ _ At)|]].
unfold gas_cell;rewrite Keep;[exact Read|].
unfold system_early_catalog_cells;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
Qed.
End Qz29e9.

Module Qz29ea.
Import Qzcff Qzd64 Qz9ec.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Lemma returning_ext_target {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(system_after_new,s)=(Some(panSem.Return ret),t) ->
exists target,has_word s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(shaped_one arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import Qzce2.
Import Qze61.
Theorem returning_system_first_mark input ctxt s0 k sys fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
exists mid mark after target,evaluate(Qz996.fresh_tx_call,sys)=(None,mid) /\
has_word sys(strlit "target")target /\state_frame mark=state_frame mid /\has_word mark(strlit "addr")target /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached (function_body guestFn_process_unchecked_system_transaction)sys(after_account_mark(function_body guestFn_get_account_optional))after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\system_code_continuation sys result fin target ret.
Proof.
intros D start At Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
change(evaluate(Seq Qz996.fresh_tx_call system_after_new,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(returning_sequence Qz996.fresh_tx_call _ _ _ _ eq_refl Run)as(mid & Fresh & Tail).
assert(R:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(mapped_preserved _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret (proj1 Mm) Tail)as(target & Key).
assert(KeyS:has_word sys(strlit "target")target).
{ destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold has_word in Key|-*;rewrite Names in Key;exact Key. }
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached (function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(ext_return_code_memory _ _ _ _ target ev SiteEx (proj1 Mm) eq_refl Call)as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
assert(Done:after_code_constructor sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs1 & b1 & ls1 & rt1 & val1 & end1 & last1 & A1 & L1 & E1 & T1 & Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as <-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as <- <-;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as <-;now rewrite Close.
}
assert(Cont:system_code_continuation sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
exists mid,mark,after,target;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact AfterAt|exists result,value;auto]]]]]].
Qed.
End Qz29ea.

Module Qz29eb.
Import Qz9ec.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qzae5 Qz9b8 Qz9c4 Qz974 Qzcfb Qz67a.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem system_two_marks_with_code_row input ctxt s0 k sys fin lower bo off ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->
exists st last rv target,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\has_word st(strlit "addr")target /\
memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w /\(exists owner tab stop,code_row_at st owner tab stop /\w2n bo+88<=w2n owner /\w2n owner+72<=w2n tab /\allocated_through(w2n stop)(globals st) /\heap_ptr_at sys owner /\block_prefix_frame sys st owner) /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Name Small;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_mark input ctxt s0 k sys fin ret D At Run)
as(mid & mark & after & target & Fresh & Target & Frame & Addr & Mark & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qzae6.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))
by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));rewrite Entry;exact Ts).
assert(Hp2:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Entry;exact H).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(two_marks_older_block_words start sys mid mark after second st target lower owner hp M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Ts2 Hp2 U P Time)as(Old & Keep).
destruct(block_record_above_sponge _ _ start sys lower system_after_record M (declaration_base _ _ _ D) U P At Time)as(b & h & G & Hp & BoLo & BoFit & Cap).
rewrite Name in G;injection G as <-;unfold heap_ptr_at in Old;rewrite Old in Hp;injection Hp as <-.
assert(Sponge:112<=w2n sponge_frontier)by(vm_compute;discriminate).
destruct(Keep ltac:(lia))as(_ & _ & _ & Words).
assert(Pos:w2n(bo+n2w off)%w=w2n bo+off)by(apply frame_slot_offset;pose proof(w2n_lt owner);lia).
assert(Word:memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w)by(apply Words;lia).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto) ltac:(change(48<=72);lia))as(ct & limit & Row & Gap & Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (mark_read_call 8 "addr",second) (proj1 Ms) eq_refl _ _ Second);exact Ts2. }
assert(Rs:stored_record_table st owner ct limit code_row).
{ apply(live_mark_keeps_later_row second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first [change(48<=72);lia|unfold table_key_width;lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Entry;exact Src|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Entry;exact Live|change(stored_record_table(state_frame second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:allocated_through(w2n limit)(globals st)).
{ apply(mark_heap_credit (w2n limit) _ (proj1 mark_heap_checks) second st _ Ms ltac:(exists hp;split;[exact Hp2|lia]) Second Logic.I). }
exists st,last,rv,target;split;[exact St|split;[exact Read|split;[lia|split;[exact AddrS|split;[exact Word|split]]]]].
- exists owner,ct,limit;split;[exact(conj TsS Rs)|split;[lia|split;[lia|exact(conj Credit(conj Old(Keep ltac:(lia))))]]].
- exists result;auto.
Qed.
End Qz29eb.

Module Qz29ec.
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
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz634 Qz10eb Qz1a3 Qz29db Qz9b7.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition lookup_workspace_observer(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional" \/ f=strlit "memeq" \/ f=strlit "htab_get")
|_=>false end.
Example lookup_workspace_sites:forallb(excluded_entry lookup_workspace_observer Qz5da.writer_family)(functions guestAst)=true /\
lookup_workspace_observer after_block_read=true /\lookup_workspace_observer(function_body guestFn_get_code)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_lookup_workspaces {F} p0(start sys en:state 64 F) lower bo:
lookup_workspace_observer p0=true ->
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start sys_body sys ->reached sys_body sys p0 en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
pointer_property(above_floor(w2n bo+88))en /\w2n sponge_frontier<=w2n bo /\
exists key buf,w2n key+64<=w2n bo /\w2n buf+64<=w2n bo /\forall p st,reached p0 en p st ->
FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)nibble_key=Some(ValWord buf) /\
keccak_scratch_layout st sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros Observe M B U P Root Visit Time Name;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(T:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);lia).
destruct(observed_block_allocation _ _ start sys lower system_after_record M B U P Root T)as(b & init & Bo & I & Hp & From).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers sys_body=true) Visit)),Bo in Name;injection Name as Eq;subst b.
destruct(block_record_above_sponge _ _ start sys lower system_after_record M B U P Root T)as(b & h & G & H & Front & Room & Cap).
rewrite Bo in G;injection G as Eq;subst b.
split;[refine(observed_output_floor lookup_workspace_observer sys_body sys en p0 (w2n bo+88) (proj1 lookup_workspace_sites) C (proj2 ext_floor_checks) _ Visit Observe);exists h;auto|].
split;[exact Front|].
destruct(output_storage_key start init bo M B I Hp)as(key & KLow & K).
destruct(output_nibble_workspace start init bo M B I Hp)as(buf & NLow & N).
exists key,buf;split;[exact KLow|split;[exact NLow|intros p st At]].
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ From (Qz1a3.reached_trans _ _ _ _ _ _ Visit At))as Path.
exact(conj(K _ _ Path)(conj(N _ _ Path)(output_descendant_sponge start init st output_init p M B eq_refl I Path))).
Qed.
End Qz29ec.

Module Qz29ed.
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
Import Qz5f5 Qz46c Qz320 Qz46b Qzfe0 Qz5f2.
Import Qz3a5 Qz5fa Qzfe1 Qz4d1 Qz19b Qz2f4 Qz34f Qz5f9 Qz5f8 Qz1c8.
Import Qzfe2 Qz99b Qz4da Qzfe3 Qz2fc Qzb19 Qz9ff Qz4bf Qz159 Qz431 Qz31c.
Example receipt_call_dominates_merge:
forallb(cut_entry transaction_route_mark tx_merge_marker(fun _=>true))(functions guestAst)=true /\
before_cut transaction_route_mark tx_merge_marker(fun _=>true) Qz1d.entry_call=true /\
before_cut transaction_route_mark tx_merge_marker(fun _=>true) tx_merge_body=false /\
guest_sites transaction_route_mark Qz1d.entry_call=[invoke_message] /\
incoming_slot tx_merge_marker(strlit "out")message_continuation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guestAst guest_table message_continuation tx_merge_body message_wrapper.
Theorem matching_receipt_call {F}(start before:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start tx_merge_body before ->
exists site ls ret out,
let en:=set_locals ls(dec_clock site)in
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached Qz1d.entry_call start invoke_message site /\
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) /\
reached Qz1d.entry_call start message_wrapper en /\reached Qz1d.entry_call start message_continuation caller /\
reached message_continuation caller tx_merge_body before /\has_word before(strlit "out")out /\clock before<=clock ret.
Proof.
intros C At;destruct receipt_call_dominates_merge as(Closed & Root & Bad & Only & Slot).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad At)as(p & site & Tag & Seen & Path).
pose proof(reached_selected _ _ _ _ _ C Seen Tag)as In;rewrite Only in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Seen)as Cs.
destruct system_out_excludes_transaction as(Ex & _ & Mark & _).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & caller & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|].
unfold invoke_message in Edge;inversion Edge;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
pose proof(excluded_body _ _ Ex _ _ _ _ _ _ Cs H (eq_refl:outside_transaction_entry(strlit "process_message_call")=true))as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ Cs Edge) No Tail);congruence.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof H as(vs & A & L & _)end.
unfold lookup_code in L;rewrite Cs,output_wrapper_decl in L;destruct(_ && _)%bool in L;[injection L as Body Loc Shape;subst|discriminate].
destruct(shaped_one val ltac:(congruence))as(out & ->).
pose proof(child_code _ _ _ _ Cs Edge)as Cc.
pose proof(spine_caller_path _ _ Ex _ receipt_spine_checked _ _ _ Cc Tail Mark)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way Slot)as Name.
match goal with H:Qz7e.entry_call _ _ _ _ ?ls _,R:evaluate(_,_)=(Some(panSem.Return _),?ret) |- _=>exists site,ls,ret,out end;
cbn zeta;split;[exact Seen|split;[assumption|split;[assumption|split;[eapply reached_child;[exact Seen|eapply bound_run;eassumption]|]]]].
split;[eapply reached_child;eassumption|split;[exact Tail|split;[unfold has_word;rewrite Name;apply bind_same|exact(path_clock_bound _ _ _ _ Tail)]]].
Qed.
End Qz29ed.

Module Qz29ee.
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
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Import Qz64 Qzfea Qz183e Qz4b2.
Import Qz29ed Qz14b3 Qz5f6 Qz63b Qzfe1.
Import Qz4d1 Qz516 Qze6b Qz9b6 Qze68 Qz4da Qz4be Qz4bf Qz29d Qz99b Qz5da Qz2207.
Definition system_environment_start (p:prog 64):=match p with
|DecCall _ _ f [] (Seq (Store _ (Var Global g)) _) =>bool_decide(f=strlit "te_new") && bool_decide(g=strlit "vm_system_address")
|_=>false end.
Example system_environment_after_record:
forallb(cut_entry alloc_output_mark system_environment_start before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark system_environment_start before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark system_environment_start before_block_output system_ext_tail=false /\
forallb(excluded_entry system_environment_start Qz5da.writer_family)(functions guestAst)=true /\
excludes_site system_environment_start Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry system_environment_start clear_family)(functions guestAst)=true /\excludes_site system_environment_start clear_family clear_output=true /\
system_environment_start output_init=false /\system_environment_start(Seq clear_output output_tail)=false /\system_environment_start system_ext_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz29ee.

Module Qz29ef.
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
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a.
Theorem code_lookup_prior_word {F}(s t:state 64 F)hp owner tab stop buf ret a:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
w2n buf+52<=w2n a ->w2n a+8<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor AfterKey Older Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun mg=>fst mg a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & Wz)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0048.Qzae6.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
assert(Fr:=empty_mark_byte_frame u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun mg=>fst mg a) All:memory t a=memory mid a).
rewrite(Fr a ltac:(left;lia));change(memory z a=memory s a);rewrite Wz by(right;lia).
exact(f_equal(fun mg=>fst mg a) Before).
Qed.
End Qz29ef.

Module Qz29f0.
Import Qz9ec.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qz29ec Qz29eb Qzcfa Qzd0d Qzd19 Qz1dd8 Qz973 Qz972 Qz684 Qz8c Qz634.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzcfb.


Import Qz9b8 Qz67a Qz67d.
Import Qzefd Qzd6c Qzd78 Qz974 Qz994.
Definition reusable_read_record {F}(en:state 64 F) bo owner tab:=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 (table_address r) /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\Qz9fd.table_stride r=24 /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
table_outside_segment base bytes (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qz9fd.table_stride r).
Theorem reusable_read_preserves_row_word {F}(en fin:state 64 F)bo off owner tab stop val:
mapped en ->code_row_at en owner tab stop ->off+8<=72 ->reusable_read_record en bo owner tab ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->
code_row_at fin owner tab stop /\memory fin(bo+n2w off)%w=memory en(bo+n2w off)%w.
Proof.
intros M (Ts & Row) Small (bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Outside) Mark.
destruct(returning_block_mark en fin bs (table_address r) val (proj1 M) Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
set(regions:=fun (base:word 64)(bytes:N)=>(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88)).
assert(Ranges:forall b n,regions b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n In;destruct(Outside b n In)as(Lo & Hi & _);unfold regions in In;intuition lia. }
assert(Cells:forall b n a,regions b n ->contained_word b n a ->memory fin a=memory en a).
{ intros b n a In Cell;destruct(Outside b n In)as(Lo & Hi & Apart).
change(memory(state_frame fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:reusable_instance_ready u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame en u hp hp (table_address r) (table_bytes r) (Qz9fd.table_stride r) 3 (table_arrays_at r) Content (N.le_refl _) Width Stride).
- exact(f_equal (@memaddrs 64 _) Entry).
- exact(f_equal (@be 64 _) Entry).
- intros b0 n0 cell Seg At;change(memory(state_frame u)cell=memory en cell);now rewrite Entry. }
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Entry).
rewrite(reusable_set_segment u z hp r key (n2w 1) rv Ru Hu Cap Mu T K V Call b n a Lo (proj1(proj2(Ranges b n In))) Hi Apart Cell).
change(memory(state_frame u)a=memory en a);now rewrite Entry. }
split.
- split.
+ rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (record_read,en) (proj1 M) eq_refl _ _ Mark);exact Ts.
+ apply(protected_transaction_row en fin owner tab stop (Build_record_table 40 52 56 8) hp regions (proj1(evaluate_invariants _ _ _ _ Mark)) Row ltac:(change(48<=72);lia));unfold regions;intuition.
- assert(In:regions bo 72)by(unfold regions;auto).
destruct(Ranges _ _ In)as(_ & _ & Hi);apply(Cells bo 72 _ In);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz29f0.

Module Qz29f1.
Import Qz9ec.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qz29ec Qz29eb Qzcfa Qzd0d Qzd19 Qz1dd8 Qz973 Qz972 Qz684 Qz8c Qz634.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzcfb.


Import Qz9b8 Qz67a Qz67d Qz994 Qz29f0.
Definition live_system_read_segments {F}(en:state 64 F) target bo owner tab:=
exists block bs heap owns,
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 block /\
owned_heap_table en heap block 20 24 (separated_segments owns block 24) /\
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) /\
owns bo 72 /\owns owner 72 /\owns tab 88 /\
(forall a,query_words target 20 a ->exists base bytes,owns base bytes /\contained_word base bytes a) /\
w2n target+20<=dimword 64 /\heap_ptr_at en heap /\aligned 3 heap /\w2n heap<=w2n heap_limit /\sourceBase<=w2n block.

Definition system_read_segments {F}(en:state 64 F) target bo owner tab:=
(exists bs block frontier,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
leaf_table_slot en bs 72 block /\empty_owned_table en frontier block 20 24 no_segments /\w2n frontier<=w2n bo) \/
(live_system_read_segments en target bo owner tab \/ reusable_read_record en bo owner tab).

Theorem matched_block_lookup_code_row input ctxt s0 k sys st last lower bo off target owner tab stop rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->reached body sys block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
code_row_at st owner tab stop ->has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->system_read_segments en target bo owner tab) ->
code_row_at last owner tab stop /\memory last(bo+n2w off)%w=memory st(bo+n2w off)%w.
Proof.
intros D start Sys At U P Time Name Small Old Gap Credit Row Addr Run Physical.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Ms.
destruct(block_lookup_frame_reached_read _ st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- split;[change(code_row_at(state_frame last)owner tab stop)|change(memory(state_frame last)(bo+n2w off)%w=memory st(bo+n2w off)%w)];now rewrite Eq.
- assert(Re:code_row_at en owner tab stop)by(change(code_row_at(state_frame en)owner tab stop);now rewrite Entry).
pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof Credit as Floor0;destruct Floor0 as(h0 & H0 & Size0 & Cap0).
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt h0);lia).
assert(Both:code_row_at fin owner tab stop /\memory fin a=memory en a).
{ destruct(Physical en MarkAt Entry Key)as[(bs & block & frontier & Bs & Slot & Empty & Before)|Live].
- split.
+ apply(code_row_after_empty_read en fin owner tab stop val Me Re);[|exact Mark].
exists bs,block,frontier;repeat first [exact Bs|exact Slot|exact Empty|split];try lia.
rewrite frame_slot_offset by(pose proof(w2n_lt h0);lia);lia.
+ destruct(empty_block_read_frame en fin bs block frontier 20 24 val Me Bs Slot Empty Mark)as(_ & _ & Cells);apply Cells;lia.
- destruct Live as[Live|Reusable];[|exact(reusable_read_preserves_row_word en fin bo off owner tab stop val Me Re Small Reusable Mark)].
destruct Live as(block & bs & heap & owns & Bs & Slot & Table & Range & Bo & Owner & Header & Query & FitK & Heap & Al & CapH & Low).
pose proof(owned_block_read_frame en fin bs block heap target val owns Me Bs Slot Key Table Range Query FitK Heap Al CapH Low Mark)as(_ & Gl & Cells).
split.
+ destruct Re as(Ts & Empty);split;[rewrite Gl by(left;reflexivity);exact Ts|].
exact(protected_transaction_row en fin owner tab stop (Build_record_table 40 52 56 8) heap owns (proj1(evaluate_invariants _ _ _ _ Mark)) Empty ltac:(change(48<=72);lia) Owner Header Range Cells).
+ pose proof(Range _ _ Bo)as Span.
apply(Cells bo 72 a Bo);unfold contained_word;lia. }
destruct Both as(Rf & W).
assert(Ce:allocated_through(w2n stop)(globals en))by(change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Entry).
pose proof(mark_heap_credit (w2n stop) _ (proj2 mark_heap_checks) en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:allocated_through(w2n stop)(globals before))by(change(allocated_through(w2n stop)(globals(state_frame before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
assert(Rb:code_row_at before owner tab stop)by(change(code_row_at(state_frame before)owner tab stop);now rewrite Next).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) Here));exact Name).
destruct(system_lookup_workspaces after_block_read start sys before lower bo (proj1(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
split.
+ change(code_row_at(state_frame last)owner tab stop);rewrite Exit;change(code_row_at done_ owner tab stop).
exact(initialized_witness_code_row input ctxt s0 k before done_ hp nib owner tab stop lower rv D
(Qz1a3.reached_trans _ _ _ _ _ _ Sys Here) Rb H Cap ltac:(lia) ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) U P Read ltac:(lia)).
+ pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D (Qz1a3.reached_trans _ _ _ _ _ _ Sys Here) H Cap ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) U P Read ltac:(lia))as Witness.
change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a).
rewrite(witness_word_kept before done_ a rv (path_code _ _ (proj1 Ms) _ _ ReadAt) Witness Read).
change(memory(state_frame before)a=memory st a);rewrite Next;change(memory fin a=memory st a);rewrite W.
change(memory(state_frame en)a=memory st a);now rewrite Entry.
Qed.
End Qz29f1.

Module Qz29f2.
Import Qz9ec.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qz29ec Qz29eb Qzcfa Qzd0d Qzd19 Qz1dd8 Qz973 Qz972 Qz684 Qz8c Qz634.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz29ef Qzae8.


Import Qz29f1.
Definition system_block_lookup_ownership {F}(sys:state 64 F) lower bo:=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->has_word st(strlit "addr")target ->code_row_at st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
heap_ptr_at sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->system_read_segments en target bo owner tab.
End Qz29f2.

Module Qz29f3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3 Qz436.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ee.
Import Qz437 Qz22 Qz19d Qz9ff Qzcdf.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import Qz46 Qzd51 Qzd19 Qzd18 Qzcec Qz9ef Qz9ed.
Import Qz9f2 Qz9f3 Qz9f1 Qz9f6 Qzd52 Qzcf5 Qzd05 Qz99a Qz2f5 Qzc97.
Import Qzd1a.
Import Qzd53.
Import Qzcf6 Qz67b.
Theorem request_lookup_region_word (checked:bool) input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(request_system_body checked)sys ->
reached(request_system_body checked)sys block_lookup_tail st ->
has_word sys(strlit "target")key ->has_word st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
owned_block_read_layout st cap bs tab owns ->w2n cap+24<=w2n hp ->
heap_ptr_at st hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
forall base bytes a,owns base bytes ->contained_word base bytes a ->w2n bs<=w2n a ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds base bytes a Member Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Site)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail st st t key rv (reached_root _ _) (proj1 Ms) Key Run)as[Frame|(en & fin & before & last & v & At & Frame & KeyE & Mark & Next & _ & After & End & Exit)].
- change(memory(state_frame t)a=memory(state_frame st)a);rewrite Frame;reflexivity.
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact Ms).
assert(Re:owned_block_read_layout en cap bs tab owns)by(change(owned_block_read_layout(state_frame en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs & Slot & Low & Gap & Fit & _).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(checked_target_before_block input ctxt s0 k sys key D Root Target)|exact(initialized_system_target_before_block input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner & Bo & Older).
pose proof(reached_trans _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")after_init_name(request_system_body checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc97.block_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) C MarkSite)),Bo in Bs;injection Bs as <-.
destruct(record_owned_block_read en fin hp owner tab key v owns Me (enlarge_block_cap en cap hp owner tab owns Re ltac:(lia)) He Al Hi Bounds KeyE (older_block_key en hp tab key ltac:(lia) ltac:(lia)) Mark)as(markhp & Hm & Am & Span & Rm).
destruct(Bounds base bytes Member)as(Lo & Min & Top).
pose proof(owned_block_mark_words en fin cap owner tab hp v owns Me Re ltac:(lia) He Hi Mark base bytes Member Lo Min Top a Cell)as KeepMark.
assert(Rb:owned_block_read_layout before markhp owner tab owns)by(change(owned_block_read_layout(state_frame before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:heap_ptr_at before markhp)by(change(heap_ptr_at(state_frame before)markhp);rewrite Next;exact Hm).
pose proof(reached_return_time _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(checked_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))|exact(returned_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))]):exists stop,heap_ptr_at last stop /\ w2n markhp<=w2n stop<=w2n heap_limit /\block_read_layout last stop owner tab /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop & H & Lim & L & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
assert(Rl:owned_block_read_layout last markhp owner tab owns)by(apply(block_middle_frame before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
change(memory(state_frame t)a=memory(state_frame st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by(unfold contained_word in Cell;lia).
change(memory(state_frame before)a=memory en a);rewrite Next;exact KeepMark.
Qed.
End Qz29f3.

Module Qz29f4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3 Qz436.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ed Qz9ee.
Import Qz22 Qz437 Qzd04 Qz9f4 Qzce3 Qzd07 Qzd08.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzd00.
Import Qz17cd Qzd09 Qz9f6 Qz9f2 Qz9f3 Qzcf6 Qz46.
Import Qzd1d Qzd03 Qzd53 Qz9bd.
Import Qz29f3 Qz67b Qzcff Qzdb.
Theorem checked_invocation_protected_entry input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock wrapper ->
exists lookup codefin cv ready owner addr ct ce cur,
reached Qz1d.entry_call start(function_body guestFn_process_checked_system_transaction)sys /\
reached(function_body guestFn_process_checked_system_transaction)sys(function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(function_body guestFn_process_checked_system_transaction)sys checked_after_code ready /\
follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\state_frame ready=state_frame codefin /\
heap_ptr_at sys owner /\clock wrapper<=clock sys /\
forall bs tab prior,owned_block_read_layout sys owner bs tab prior ->
(forall b n,prior b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n owner) ->
exists next,heap_ptr_at lookup next /\w2n cur<=w2n next<=w2n heap_limit /\
code_row_at lookup owner ct ce /\separated_address_row lookup owner addr cur ct ce /\
owned_block_read_layout lookup next bs tab (protected_system_regions prior owner cur) /\
forall b n a,prior b n ->contained_word b n a ->w2n bs<=w2n a ->memory lookup a=memory sys a.
Proof.
intros D start Site Path U P Cut.
destruct(checked_invocation_lookup_prefix input ctxt s0 k sys wrapper lower D Site Path U P Cut)as(st & fin & rv & lookup & codefin & cv & ready & target & owner & addr & ct & ce & cur & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & SysTarget & Target & Base & SysTime & Cr & Ar & FinFrame & Prefix & Carry & Slice & AM).
exists lookup,codefin,cv,ready,owner,addr,ct,ce,cur;do 8(split;[assumption|]).
intros bs tab prior Rows Bounds.
pose proof Rows as(_ & _ & Low & Gap & Fit & _).
assert(Floor:112<=w2n owner)by(assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
set(owns:=protected_system_regions prior owner cur).
pose proof(prefix_keeps_owned_block sys st owner owner bs tab owns (Prefix Floor)(N.le_refl _)(protect_fresh_transaction sys owner cur bs tab prior Rows))as St.
pose proof Ar as(_ & _ & O & T & CE & Limit & _).
assert(Sizes:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n cur).
{ intros b n [Old|(H & S & _ & E)];[destruct(Bounds b n Old)as(H & S & E)|];repeat split;lia. }
destruct(request_system_owned_lookup true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia) U P St ltac:(lia) Ptr Al Hi Sizes)as(h & H & Lim & RowsF & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Af:separated_address_row fin owner addr cur ct ce)by(apply(separated_address_frame st fin owner addr cur ct ce Ar Ts Dom Byte);intros;apply Keep;lia).
assert(Cf:code_row_at fin owner ct ce).
{ apply(code_row_frame_cells st fin owner ct ce Cr Ts Dom);unfold gas_cell;intros;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt cur);lia);lia. }
destruct(AM h H Lim Af)as(next & Np & More & An).
destruct(Slice h h bs tab H (proj2 Lim)(N.le_refl _)(owned_block_layout_forget _ _ _ _ _ RowsF))as(other & Ho & _ & Bl).
destruct(FinFrame h H (proj2 Lim))as(Dl & El & Ml).
exists next;split;[exact Np|split;[lia|split;[exact(Carry Cf)|split;[exact An|]]]].
split.
- apply(enlarge_block_cap lookup h next bs tab owns);[|lia].
apply(block_middle_frame fin lookup h bs tab owns RowsF);[rewrite(proj1 Bl),(proj1 RowsF);reflexivity|exact Dl|exact El|intros;apply Ml;lia].
- intros b n a Member Cell Above;destruct(Bounds b n Member)as(Blo & Bsz & Bend).
pose proof(request_lookup_region_word true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia) U P St ltac:(lia) Ptr Al Hi Sizes b n a (or_introl Member) Cell Above)as W.
rewrite Ml by(unfold contained_word in Cell;lia);rewrite W;destruct(Prefix Floor)as(_ & _ & _ & Words);apply Words;unfold contained_word in Cell;lia.
Qed.
End Qz29f4.

Module Qz29f5.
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
Import Qzce7 Qzce4 Qzcdb Qzcd2.
Import Qzce5 Qzce6 Qz50.
Import Qzcf3 Qz9f2 Qz9f6 Qzcef Qzced Qz9ec.
Import Qzd54 Qzd24.
Import Qzd55 Qzd5a.
Definition ordered_request_output {F}(s:state 64 F)bo arr idx:=request_output_state s bo arr idx /\
forall buf bs,FLOOKUP(globals s)sk_key=Some(ValWord buf) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n bs<=w2n bo /\w2n buf+64<=w2n bo.
End Qz29f5.

Module Qz29f6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3 Qz436.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ed Qz9ee.
Import Qz22 Qz437 Qzd04 Qz9f4 Qzce3 Qzd07 Qzd08.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzd00 Qzcff.
Import Qzd09 Qz516 Qz9f2 Qzd0a Qz9f6 Qzd04 Qzd0b Qzcfe.
Import Qzd1b Qzd03 Qzd1d Qz9bd Qzcf3 Qzcf4 Qzd01.
Import Qzd1e Qz29f4 Qz29ef Qz29f5 Qzd55 Qzd24 Qzd27.
Import Qzd54 Qzd5a Qzdb Qz67b Qz46.
Theorem checked_after_code_output input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_checked_system_transaction)sys ->
follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->
lower<=clock wrapper ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordered_request_output sys bo arr idx ->
exists ready hp,reached(function_body guestFn_process_checked_system_transaction)sys checked_after_code ready /\
follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\
ordered_request_output ready bo arr idx /\heap_ptr_at ready hp /\w2n hp<=w2n heap_limit.
Proof.
intros D start Root Path Cut U P ((base & buf & bs & tab & Hb & K & Low & OutGap & Fields & Rows) & Ordered).
pose proof(Ordered buf bs K(proj1 Rows))as(Below & Away).
destruct(checked_invocation_protected_entry input ctxt s0 k sys wrapper lower D Root Path U P Cut)as(lookup & fin & cv & ready & owner & addr & ct & ce & cur & _ & Look & Code & Visit & Route & Frame & Base & Time & Input).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(checked_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(key & actual & Ptr & Gap & Stable).
unfold heap_ptr_at in Ptr,Hb,Base;rewrite Base in Ptr,Hb;injection Ptr as <-;injection Hb as <-.
pose proof(Stable _ _ (reached_root _ _))as Sk;rewrite K in Sk;injection Sk as <-.
set(prior:=request_output_regions buf bo arr)in *.
destruct Fields as(Bo & Ends & (hp0 & Ptr0 & Fit & High) & Cells).
rewrite Base in Ptr0;injection Ptr0 as <-.
assert(Bounds:forall b n,prior b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n owner)by(intros b n [[-> ->]|[[-> ->]|[-> ->]]];repeat split;lia).
destruct(Input bs tab prior Rows Bounds)as(next & Pn & Room & Cr & Ar & Bl & Old).
pose proof Ar as(_ & _ & O & T & CEnd & Limit & _).
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Look).
pose proof(Stable _ _ Look)as Key.
destruct(initial_code_table_after_lookup lookup fin next owner ct ce buf cv Ml Pn (proj2 Room) Cr ltac:(lia) ltac:(lia) ltac:(lia) Key ltac:(lia) Code)as(Post & _).
set(owns:=protected_system_regions prior owner cur).
assert(Tab:owns ct (w2n ce-w2n ct))by(right;unfold block_middle;repeat split;lia).
pose proof(owned_block_code_lookup lookup fin next owner ct ce buf cv bs tab owns Ml Pn (proj2 Room) Cr ltac:(lia) ltac:(lia) ltac:(lia) Key ltac:(lia) Bl (or_introl(or_introl(conj eq_refl eq_refl)):owns buf 64) Tab Code)as Done.
assert(Hr:heap_ptr_at ready next)by(change(heap_ptr_at(state_frame ready)next);rewrite Frame;exact Post).
exists ready,next;split;[exact Visit|split;[exact Route|split;[|exact(conj Hr(proj2 Room))]]].
assert(Br:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 Qzd5a.output_tail_keeps_record) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key(strlit "bo")outside_block_execution(function_body guestFn_process_checked_system_transaction)=true) Visit));exact Bo. }
assert(RowsR:owned_block_read_layout ready next bs tab prior).
{ change(owned_block_read_layout(state_frame ready)next bs tab prior);rewrite Frame.
apply(block_ownership_restrict fin next bs tab owns prior);[intros;now left|exact Done]. }
pose proof(Stable _ _ Visit)as Sk.
split;[|intros buf' bs' K' B';rewrite Sk in K';injection K' as <-;rewrite(proj1 RowsR)in B';injection B' as <-;auto].
exists next,buf,bs,tab;split;[exact Hr|split;[exact Sk|split;[exact Low|split;[exact OutGap|split;[|exact RowsR]]]]].
split;[exact Br|split;[exact Ends|split;[exists next;split;[exact Hr|lia]|]]].
intros off value Member;pose proof(Cells off value Member)as(Sz & Dom & W);split;[exact Sz|split].
- rewrite(proj2(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Visit)),<-(proj2(path_mapped _ _ _ _ M Root));exact Dom.
- assert(Off:off=56 \/off=64)by(destruct Member as[E|[E|[]]];apply(f_equal fst)in E;cbn in E;auto).
assert(Addr:w2n(bo+n2w off)%w=w2n bo+off)by(apply frame_slot_offset;pose proof(w2n_lt owner);lia).
change(memory(state_frame ready)(bo+n2w off)%w=Word value);rewrite Frame.
change(memory fin(bo+n2w off)%w=Word value).
rewrite(code_lookup_prior_word lookup fin next owner ct ce buf cv (bo+n2w off)%w Ml Pn (proj2 Room) Cr ltac:(lia) ltac:(lia) ltac:(lia) Key ltac:(lia) ltac:(lia) ltac:(lia) Code).
rewrite(Old bo 72 (bo+n2w off)%w (or_intror(or_introl(conj eq_refl eq_refl))) ltac:(unfold contained_word;lia) ltac:(lia));exact W.
Qed.
End Qz29f6.

Module Qz29f7.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qza18 Qza19 Qza1c Qz4b Qz162 Qz3c Qz1b.
Import Qzd4c Qzb24 Qz2a0 Qz46 Qzd01 Qz9f3 Qzcf6 Qz1.
Import Qz1a2 Qzd4d Qz183 Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qz9f2 Qzcf3 Qzcf4 Qz1d Qz7e Qz19d Qz8c Qz9b4 Qz2ff Qzd53.
Import Qzd54 Qzd55.
Import Qz1472.
Import Qzd24 Qz9f6 Qzdb.
Lemma small_allocate_request_output {F}(s fin:state 64 F)bo arr idx rv:
code s=guest_table ->has_word s(strlit "n")(n2w 8) ->request_output_state s bo arr idx ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return rv),fin) ->
request_output_state fin bo arr idx.
Proof.
intros C N (hp & buf & bs & tab & H & Sk & Low & Gap & (B & BoEnd & (base & Q & Fits & Hi) & Fields) & Rows) Run.
unfold heap_ptr_at in H;rewrite H in Q;injection Q as <-.
destruct(heap_alloc_return _ _ _ _ C N Run)as(p & Ptr & Grow & Limit & Out & Mem & G).
rewrite H in Ptr;injection Ptr as <-;set(stop:=heap_next hp(n2w 8))in *.
specialize(Grow Hi);destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split]].
+ exists stop;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
+ intros off value V;destruct(Fields _ _ V)as(Size & D & W);split;[exact Size|split;[rewrite Dom;exact D|unfold gas_cell in *;now rewrite Mem]].
- apply(enlarge_block_cap fin hp stop bs tab _);[|lia].
apply(block_middle_frame s fin hp bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem].
Qed.
End Qz29f7.

Module Qz29f8.
Import alist.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd02 Qz996 Qz31c Qz60f Qz9ff.
Import Qzcf6 Qzd1e Qzd03 Qz9bd Qzcf3 Qzd01 Qzd00 Qzd1b Qz9f2 Qz9f3.
Import Qzd1f Qz29f6 Qz29f5 Qzd55 Qz29f7 Qz1472.
Theorem checked_forward_output input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_checked_system_transaction)sys ->
follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->
lower<=clock wrapper ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordered_request_output sys bo arr idx ->request_output_state wrapper bo arr idx.
Proof.
intros D start Root Path Cut U P Tab.
destruct(checked_after_code_output input ctxt s0 k sys wrapper lower bo arr idx D Root Path Cut U P Tab)as(ready & hp & At & Route & St & H & Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1(path_mapped _ _ _ _ M Root)) _ _ At)as C.
destruct Route as(p & mid & [= <-] & Step & q & after & [= <-] & Entry & _ & ->).
change(child_run(Seq checked_code_guard checked_alloc)ready checked_alloc mid)in Step;inversion Step;subst.
match goal with H:evaluate(checked_code_guard,_)=(None,_) |- _=>apply falling_code_guard in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]checked_forward) ready checked_forward wrapper)in Entry.
inversion Entry;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as <-.
all:assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity);
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
change(evaluate(function_body guestFn_alloc,en)=(Some(panSem.Return rv),fin)) in Run;
assert(Se:request_output_state en bo arr idx)by(exact(request_output_same ready en bo arr idx eq_refl eq_refl eq_refl eq_refl (proj1 St)));
pose proof(small_allocate_request_output en fin bo arr idx rv C eq_refl Se Run)as Last;
exact(request_output_same fin _ bo arr idx eq_refl eq_refl eq_refl eq_refl Last) end.
Qed.
End Qz29f8.

Module Qz29f9.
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
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Import Qz64 Qzfea Qz183e Qz4b2.
Import Qz29ed Qz14b3 Qz5f6 Qz63b Qzfe1.
Import Qz4d1 Qz516 Qze6b Qz9b6 Qze68 Qz4da Qz4be Qz4bf Qz29d Qz99b Qz5da Qz2207.
Import Qz249 Qz995 Qzc2c Qz9ff Qz29ee Qz1876 Qz10b9 Qz684 Qz2a0 Qz321 Qz248.
Import Qz29e3 Qz5f5 Qz5f4 Qz50 Qz8c.
Import Qz1676 Qzd86 Qz4d6 Qzfec.

Import Qz1a3.

(* system_route_descriptor_word with the route and the incorporation reached inside one system body run. *)
Theorem system_route_descriptor_word_local {F}(start sys w t:state 64 F) lower (req a msg:word 64) rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->w2n a+8<=w2n req ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w ->allocated_through(w2n req)(globals w) ->has_word w(strlit "m")msg ->
evaluate(system_route,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,state_frame en=state_frame w ->reached(function_body guestFn_process_unchecked_system_transaction)sys message_wrapper en ->reached Qz1d.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz7e.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
(forall en z out,state_frame en=state_frame w ->forall u v,reached Qz1d.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->w2n req<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a) ->
memory t a=memory w a.
Proof.
intros M B U P Small Sys RootL Name Msg Run Time Wrapper Merge.
pose proof(reached_trans _ _ _ _ _ _ Sys RootL)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
change(reached Qz1d.entry_call start system_out_bind w)in Root.
change(reached(function_body guestFn_process_unchecked_system_transaction)sys system_out_bind w)in RootL.
change(evaluate(system_out_bind,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)by(vm_compute;reflexivity).
pose proof(system_message_target start w msg lower M B Root U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Msg)as(ptr & Good & Region & Field).
rewrite Binding in Root,RootL,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ RootL Run)as(vs & body & ls & rt & val & z & last & Args & Look & En & Call & Post & Tail & Frame & Clock).
destruct route_callers as(_ & _ & _ & _ & Fn & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Arg:has_word(set_locals ls(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look];reflexivity. }
set(en:=set_locals ls(dec_clock w))in *.
destruct(message_buffer_allocated en z val C Call)as(out & -> & Heap & Room).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in *.
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Suffix).
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Here:reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite system_incorporate_shape in Suffix.
destruct(returning_sequence system_incorporate_call _ _ _ _ eq_refl Suffix)as(v & Inc & Mark).
assert(AtMark:reached(function_body guestFn_process_unchecked_system_transaction)sys system_mark_dec v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct Name as(h & H & Rm & Cap).
change(heap_ptr_at w out)in Heap;unfold heap_ptr_at in Heap;rewrite H in Heap;injection Heap as ->.
assert(O:has_word u(strlit "out")out)by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:has_word v(strlit "out")out).
{ destruct(ordinary_call_exit _ _ _ _ _ Inc Logic.I)as(x & q & l & sh & value & end_ & _ & _ & _ & _ & ->);exact O. }
assert(Older:w2n a+8<=w2n out).
{ lia. }
pose proof(system_mark_return_preserves_earlier start v last lower out _ rv M B U P(reached_trans _ _ _ _ _ _ Sys AtMark)Ov Older ltac:(lia) Mark)as Clean.
change(memory t a=memory w a).
rewrite(f_equal (fun s=>memory s a) Frame : memory t a=memory last a),Clean.
rewrite(Merge en z out eq_refl u v(reached_trans _ _ _ _ _ _ Sys En)Call Here eq_refl eq_refl eq_refl O Rm Inc ltac:(lia)).
apply(system_wrapper_process_word en z out a msg ptr (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys En)) Arg Region Field Good Call Older).
- specialize(Room ltac:(change(w2n out<=w2n heap_limit)in Cap;change(w2n out<=w2n heap_limit);exact Cap));change(w2n out+96<=18446744073709551616);unfold scratchStart in Room;lia.
- exact(Wrapper en z out eq_refl En (reached_trans _ _ _ _ _ _ Sys En)Call Tz Rm).
Qed.
End Qz29f9.

Module Qz29fa.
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
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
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
Import Qzd5d Qz50.
Import Qz9ec.
Import Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.

Import Qzd63 Qzd5e Qzd5c Qzc2f Qzd6c Qzc30 Qz9cc Qz6b1 Qzd62 Qzce4 Qzce6 Qzce5 Qz865 Qz869 Qz60f Qze49 Qzefd Qz67b Qz9f7 Qz39b.
Import alignment.
Import Qzd69 Qzd61.


Import Qzce3.


Import Qz4d1.
Import Qz9dc Qz5f5 Qz5f4 Qz249 Qz3a5.
Import Qzfec.
Import Qz29ee Qze68 Qze6b Qz2207.
Import Qz9ec.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qz29ec Qz29eb Qzcfa Qzd0d Qzd19 Qz1dd8 Qz973 Qz972 Qz684 Qz634.
Import Qzcfb.
Import Qz9b8 Qz67a Qz67d.
Import Qzefd Qzd78 Qz974 Qz994.
Import Qz29f0 Qzdea Qz680.
Import Qz17d3 Qzd68 Qzd6b.
Import Qz9bd Qz29f8 Qzd55 Qz29f5 Qzd6c Qz9fa.
Import Qzd5a Qzcef.
Import Qz29ef Qzae8.
Import Qz29f1.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz29f2 Qz1e18.

Import Qz29f9.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* ext_tail_word with body-local incorporation callbacks. *)
Theorem ext_tail_word_local input ctxt s0 k sys ready last lower bo(a:word 64)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start body sys ->reached body sys system_ext_tail ready ->
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo) ->w2n a+8<=w2n bo+72 ->
(forall w,reached body sys system_route w ->
(forall en z out,state_frame en=state_frame w ->reached(function_body guestFn_process_unchecked_system_transaction)sys message_wrapper en ->reached Qz1d.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz7e.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\
(forall en z out,state_frame en=state_frame w ->forall u v,reached Qz1d.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached body sys system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a)) ->
memory last a=memory ready a.
Proof.
intros D start Pr Sv Sys R Tail Tlast Name Small Cbs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
pose proof(evaluate_clock _ _ _ _ Tail)as Tready.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Root.
destruct(block_record_at_observer system_environment_start system_ext_tail start ready lower system_environment_after_record M B Pr Sv Root ltac:(lia))
as(b0 & h & Hb & H & Gap & Hi);rewrite Name in Hb;injection Hb as <-.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready last rv returning_system_constructor_path Tail)
as(w & finish & Way & Eval & Memory & Time).
destruct(environment_memory_at_wrapper sys ready w h(path_mapped _ _ _ _ M Sys)(path_mapped _ _ _ _ M Root)H Hi R Way)
as(msg & Msg & Low & Alloc & Earlier).
pose proof(reached_trans _ _ _ _ _ _ R(route_reaches _ _ _ _ _ Way))as W.
assert(Safe:w2n a+8<=w2n h)by(pose proof(w2n_lt h);lia).
rewrite(f_equal(@memory _ _)Memory:memory last=memory finish).
transitivity(memory w a);[|exact(Earlier a Safe)].
destruct(Cbs w W)as(Pm & Inc).
apply(system_route_descriptor_word_local start sys w finish lower msg a msg rv M B Pr Sv ltac:(lia)Sys W Alloc Msg Eval ltac:(lia)).
- intros en z out Same Actual Visit Call Cut Older;exact(Pm en z out Same Actual Visit Call Cut msg ltac:(lia) Older).
- intros en z out Same u v Visit Call Here Mem G Cl Out Older Inc0 Cut;exact(Inc en z out Same u v Visit Call Here Mem G Cl Out msg ltac:(lia) Older Inc0 Cut).
Qed.
End Qz29fa.

Module Qz29fb.
Import alist.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd01 Qzd02 Qz996 Qz31c Qz60f Qz9ff.
Import Qzd03 Qz9bd Qzd1f Qzd20.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Definition leads_to_forward {F} ds p:=forall(s sys:state 64 F),mapped s ->reached p s sysbody sys ->
exists w,follows_route ds p s checked_forward w /\reached checked_forward w sysbody sys.
Lemma forward_done {F}:@leads_to_forward F [] checked_forward.
Proof. intros s sys M R;exists s;exact(conj(conj eq_refl eq_refl) R). Qed.
Lemma forward_sequence {F}ds p q:Seq p q<>sysbody ->excludes_site system_body_marker outside_system p=true ->
@leads_to_forward F ds q ->@leads_to_forward F(seq_second::ds)(Seq p q).
Proof.
intros Diff No Next s sys M R;destruct(skip_excluded_system_prefix s sys p q Diff No M R)as(u & Run & Rest & At).
destruct(Next u sys (path_mapped _ _ _ _ M At) Rest)as(w & Way & Last).
exists w;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Run|exact Way]]|exact Last].
Qed.
Lemma forward_binding {F}ds name sh f args q:outside_system f=true ->
@leads_to_forward F ds q ->@leads_to_forward F(binding_tail::ds)(DecCall name sh f args q).
Proof.
intros Allowed Next s sys M R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body system_body_marker outside_system (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) H Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) p (set_locals ls(dec_clock s)) _ _ (proj1 M) No Rest)as Bad;discriminate Bad.
- lazymatch type of Rest with reached ?body ?st _ _=>destruct(Next st sys (path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ (reached_root _ s) E)) Rest)as(w & Way & Last);
exists w;split;[exists body,st;exact(conj eq_refl(conj E Way))|exact Last]end.
Qed.
Lemma checked_forward_route {F}:@leads_to_forward F forward_path checked_body.
Proof.
apply forward_sequence;[discriminate|reflexivity|].
apply forward_binding;[reflexivity|].
apply forward_sequence;[discriminate|reflexivity|].
apply forward_binding;[reflexivity|apply forward_done].
Qed.
Definition after_forward:=match checked_forward with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qz29fb.

Module Qz29fc.
Import alist.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd01 Qzd02 Qz996 Qz31c Qz60f Qz9ff.
Import Qzd03 Qz9bd Qzd1f Qzd20.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qz131 Qz3c Qz8d2 Qz29fb.
Definition returns_through_forward {F} ds p:=forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->
exists w z,follows_route ds p s checked_forward w /\evaluate(checked_forward,w)=(Some(panSem.Return v),z) /\
state_frame t=state_frame z /\clock t=clock z.
Lemma returns_forward_done {F}:@returns_through_forward F [] checked_forward.
Proof. intros s t v Run;exists s,t;exact(conj(conj eq_refl eq_refl)(conj Run(conj eq_refl eq_refl))). Qed.
Lemma returns_forward_seq {F} p q ds:falls_through p=true ->@returns_through_forward F ds q ->
@returns_through_forward F(seq_second::ds)(Seq p q).
Proof.
intros Fall IH s t v Run;destruct(returning_sequence p q s t v Fall Run)as(u & Pre & Next).
destruct(IH _ _ _ Next)as(w & z & Way & Out & Frame & Credit).
exists w,z;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Way]]|auto].
Qed.
Lemma returns_forward_bind {F} k sh f args q ds:@returns_through_forward F ds q ->
@returns_through_forward F(binding_tail::ds)(DecCall k sh f args q).
Proof.
intros IH s t v Run;destruct(returning_binding_route k sh f args q s t v Run)as(u & last & E & Tail & ->).
destruct(IH _ _ _ Tail)as(w & z & Way & Out & Frame & Credit).
exists w,z;split;[exists q,u;exact(conj eq_refl(conj E Way))|exact(conj Out(conj Frame Credit))].
Qed.
Lemma returning_throw_guard {F} g eid arg q (s t:state 64 F)v:
evaluate(Seq(If g(Raise eid arg)Skip)q,s)=(Some(panSem.Return v),t) ->
evaluate(If g(Raise eid arg)Skip,s)=(None,s) /\ evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _).
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s arg);try discriminate;destruct(_ && _)%bool;discriminate.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];auto.
Qed.
Lemma returns_forward_guard {F}g eid arg q ds:@returns_through_forward F ds q ->
@returns_through_forward F(seq_second::ds)(Seq(If g(Raise eid arg)Skip)q).
Proof.
intros IH s t v Run;destruct(returning_throw_guard _ _ _ _ _ _ _ Run)as(G & Tail).
destruct(IH _ _ _ Tail)as(w & z & Way & Body & Fr & Time);exists w,z;split;[exists q,s;split;[reflexivity|split;[apply seq_right_run;exact G|exact Way]]|auto].
Qed.
Lemma returned_checked_route {F}:@returns_through_forward F forward_path checked_body.
Proof.
apply returns_forward_seq;[reflexivity|apply returns_forward_bind].
apply returns_forward_guard,returns_forward_bind,returns_forward_done.
Qed.
End Qz29fc.

Module Qz29fd.
Import alist.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd01 Qzd02 Qz996 Qz31c Qz60f Qz9ff.
Import Qzd03 Qz9bd Qzd1f Qzd20.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qz131 Qz3c Qz8d2 Qz29fb.
Import Qz29fc Qz29f5 Qzd55 Qzd5a Qzd27 Qzcef Qzd24.
Lemma forwarded_return_has_entry {F}(start s t:state 64 F)lower v:
mapped start ->reached Qz1d.entry_call start checked_forward s ->
evaluate(checked_forward,s)=(Some(panSem.Return v),t) ->lower<=clock t ->exists en,reached checked_forward s sysbody en /\lower<=clock en.
Proof.
intros M At Run Cut;pose proof(path_mapped _ _ _ _ M At)as Ms.
change checked_forward with(DecCall(strlit "out") One (strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]after_forward:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(after_forward,?st)]=>set(cont:=st)in * end.
destruct(evaluate(after_forward,cont))as[o last]eqn:Post;injection Run as -> <-.
assert(Active:reached Qz1d.entry_call start sysbody en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]).
destruct(returning_throw_guard _ _ _ (panLang.Return(Var Local(strlit "out"))) cont last v Post)as(_ & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
change(lower<=clock z)in Cut.
exists en;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|pose proof(evaluate_clock _ _ _ _ Body);lia].
Qed.
Lemma checked_order_from_forwarded input ctxt s0 k entry w z v bo arr idx lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start checked_body entry ->follows_route forward_path checked_body entry checked_forward w ->
evaluate(checked_forward,w)=(Some(panSem.Return v),z) ->lower<=clock z ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
request_output_state entry bo arr idx ->ordered_request_output entry bo arr idx.
Proof.
intros D start Site Way Run Cut U P State;split;[exact State|intros buf bs Key Bs].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(route_reaches _ _ _ _ _ Way)as W.
destruct(forwarded_return_has_entry start w z lower v M (reached_trans _ _ _ _ _ _ Site W)Run Cut)as(en & At & Time).
pose proof(reached_trans _ _ _ _ _ _ W At)as Path.
destruct(initialized_key_before_block_output input ctxt s0 k en lower D(reached_trans _ _ _ _ _ _ Site Path)Time U P)as(key & b & blk & Sk & Bg & Order & Bl & Low).
destruct State as(hp & k0 & bs0 & tab & H & K0 & L & Gap & Fields & Rows).
pose proof(path_code _ _ (proj1 M) _ _ Site)as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_execution checked_body=true) Path)),(proj1 Fields)in Bg;injection Bg as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Keys & _).
rewrite(proj2(reached_keeps_key _ _ Keys _ _ _ _ C (eq_refl:keeps_key sk_key after_init_name checked_body=true)Path)),Key in Sk;injection Sk as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzcef.block_pointer_after_init) _ _ _ _ C (eq_refl:keeps_key(strlit "bs")after_init_name checked_body=true)Path)),Bs in Bl;injection Bl as <-;auto.
Qed.
End Qz29fd.

Module Qz29fe.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Import Qzce4 Qzcdb Qz51 Qz52 Qz2c8.
Import Qzce5 Qzce6 Qz50.

Import Qz9bd Qz31c.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Definition request_unchecked_bind(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition request_bind_site:=List.hd panLang.Skip(guest_sites request_unchecked_bind checked_body).








Lemma request_forward_frame {F}(u sys:state 64 F):
code u=guest_table ->reached request_bind_site u sysbody sys ->state_frame sys=state_frame u.
Proof.
intros Cu Path.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
set(tail:=match request_bind_site with DecCall _ _ _ _ q=>q|_=>Skip end).
change(reached(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")
[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]tail)u sysbody sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst q.
pose proof(system_body_same_entry (set_locals ls(dec_clock u)) sys Cu Rest)as <-;reflexivity.
- exfalso;pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ Cu Edge) (eq_refl:excludes_site system_body_marker outside_system tail=true) Rest)as Bad;discriminate Bad.
Qed.
End Qz29fe.

Module Qz29ff.
Import alist.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd02 Qz996 Qz31c Qz60f Qz9ff.
Import Qzcf6 Qzd1e Qzd03 Qz9bd Qzcf3 Qzd01 Qzd00 Qzd1b Qz9f2 Qz9f3.
Import Qzd1f Qz14f7 Qz14be Qzd5c Qz29fe Qz29fb.
Local Abbreviation catalog:=prior_withdrawal_catalog.






Import Qz995 Qzd03 Qz4be Qz29fe Qz29fb.
Import extra.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Definition checked_ext_entry {F}(s e:state 64 F):=exists mid ls rt,
evaluate(Qz996.fresh_tx_call,s)=(None,mid) /\
Qz7e.entry_call mid (strlit "ext_code_of") [Var Local(strlit "target")] ext ls rt /\
e=set_locals ls(dec_clock mid).
End Qz29ff.
