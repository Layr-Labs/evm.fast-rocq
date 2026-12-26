From Candidate Require Import ProofBatch0095 ProofBatch0000 ProofBatch0076 ProofBatch0088 ProofBatch0053 ProofBatch0054 ProofBatch0023 ProofBatch0003 ProofBatch0061 ProofBatch0062 ProofBatch0046 ProofBatch0040 ProofBatch0044 ProofBatch0101 ProofBatch0118 ProofBatch0035 ProofBatch0096 ProofBatch0100 ProofBatch0098 ProofBatch0002 ProofBatch0039 ProofBatch0079 ProofBatch0021 ProofBatch0006 ProofBatch0033 ProofBatch0001 ProofBatch0075 ProofBatch0045 ProofBatch0080 ProofBatch0056 ProofBatch0052 ProofBatch0057 ProofBatch0069 ProofBatch0013 ProofBatch0077 ProofBatch0011 ProofBatch0084 ProofBatch0105 ProofBatch0097 ProofBatch0091 ProofBatch0073 ProofBatch0099 ProofBatch0024 ProofBatch0038 ProofBatch0042 ProofBatch0012 ProofBatch0051 ProofBatch0064 ProofBatch0007 ProofBatch0081 ProofBatch0014 ProofBatch0036 ProofBatch0089 ProofBatch0025 ProofBatch0022 ProofBatch0026 ProofBatch0090 ProofBatch0041 ProofBatch0034 ProofBatch0028 ProofBatch0010 ProofBatch0066 ProofBatch0055 ProofBatch0116 ProofBatch0094 ProofBatch0072 ProofBatch0074 ProofBatch0067 ProofBatch0009 ProofBatch0092 ProofBatch0115 ProofBatch0037 ProofBatch0043 ProofBatch0004 ProofBatch0063 ProofBatch0018 ProofBatch0060 ProofBatch0059 ProofBatch0017 ProofBatch0019 ProofBatch0020 ProofBatch0016 ProofBatch0015 ProofBatch0083 ProofBatch0082 ProofBatch0086 ProofBatch0110 ProofBatch0005 ProofBatch0071 ProofBatch0032 ProofBatch0048 ProofBatch0087 ProofBatch0093 ProofBatch0078 ProofBatch0085 ProofBatch0070 ProofBatch0113 ProofBatch0058 ProofBatch0029.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word pan_globals pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation SourceDeclarations BaselineCompiler MachineConfigCorrect MachineInterference SourceFacts BackendConfigFacts BaselineArtifactLayout SourceOrder.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require List Lia Relations ZArith Setoid NArith Bool FMapPositive.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.compiler.backend.semantics Require targetSem wordConvs wordSem stackSem stackProps labSem labProps backendProps targetProps.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require backend_common stackLang wordLang word_to_stack stack_remove stack_names stack_to_lab backend bvl_to_bvi labLang stack_alloc stack_rawcall data_to_word lab_filter lab_to_target word_to_word wordConvs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From InitE.Compilation Require WordPipeline FrontendCrep FrontendLoops FrontendWords CompilerConfig Stack RawCalls StackAllocation StackRemoval StackNames Target Complete Sections ConcreteCertificate Frontend FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_to_labProof stack_rawcallProof word_gcFunctions lab_filterProof backendProof word_simpProof data_to_word_gcProof.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.semantics.proofs Require evaluateProps semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From InitE.Target Require Configuration ReducedTypes RegisterNameFacts ReducedEncoderCases.

Module Qz2e00.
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

Import Qz256e Qz2dff.
Theorem stable_account_commit {F}(en t:state 64 F)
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
stable_warm en t msg.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(stable_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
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
End Qz2e00.

Module Qz2e01.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz2276 Qz2279 Qz22b1 Qz24c0 Qz23fe Qz23fd Qz226b Qz2272 Qz3 Qz1eb6 Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz7e Qz115a Qz50 Qz51 Qz65a Qz1eb5 Qz1eb4 Qzd6c Qz5 Qz1181 Qz9ec Qz6b7 Qz6b0 Qz1175 Qz1173 Qz889 Qz18f4 Qz1eb8.
Open Scope N_scope.


Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).


Import Qz256e Qz256b Qz2dfe Qz2e00 Qz1a59.
Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).


Import Parameters.

Theorem warm_key_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_account_commit_key tx sender \/reserved_address_key z bs tx msg fence first sender) ->
(separated_account_commit_key tx recipient \/reserved_address_key z bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\preserves_reservations z t bs tx msg fence first /\stable_warm z t msg.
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
(separated_account_commit_key tx key \/reserved_address_key z bs tx msg fence first key)).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map) Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(commit_with_message z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.

exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(conj(fun X V=>proj1(proj2 Step X V))(stable_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run))).
- destruct(reserved_address_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & Warm).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep Warm)).
Qed.
End Qz2e01.

Module Qz2e02.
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
Import Qz993 Qz2a0 Qz9b7 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz46 Qz22 Qz1170 Qz116e Qz1159 Qz1158 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qze93 Qz1aaa Qz2ff Qz60f Qzcfa Qz7e Qzf17 Qz50 Qz1553 Qz1a3 Qz1915 Qzd6c Qz1a51 Qz1183 Qz5 Qz1d Qz256e Qz2570 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma stable_warm_interval {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->stable_warm s t msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & Warm & Gr & _) H P Le D B Keep.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(conj D(conj B(conj _ _))).
- intros off [->| ->];unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg [Low End].
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ Binding Warm Live (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _ (or_intror I)))as(Ready & Apart).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(table_segment_above_prefix s hp r bs base len Ready Seg (Apart _ _ base len Prefix Seg)).
pose proof(ready_segments_below s hp r base len Ready Seg).
apply Keep;lia.
Qed.

Lemma stable_pin {F}(origin s t:state 64 F)(bs tx msg:word 64):
state_frame t=state_frame s ->stable_warm origin s msg ->stable_warm origin t msg.
Proof. intros E I;exact(stable_warm_trans _ _ _ _ I(stable_warm_frame _ _ _ E)). Qed.

Lemma stable_account_reads {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
stable_warm origin s msg ->
(RM t /\stable_warm origin t msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run Init.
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

exact(stable_warm_trans _ _ _ _ Init(stable_account_mark s t bs pl rows n bo arr tx log builder msg fence first addr R0 M K Run)).
Qed.

Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>stable_warm origin x msg).
Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t /\Pin t.

Lemma stable_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(stable_pin origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(stable_pin origin s mark bs tx msg Entry Init)as Pm.

pose proof(stable_warm_trans _ _ _ _ Pm(stable_block_mark mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Mm Write))as Pz.
destruct(Witness before done_ ret AtWitness (runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read (stable_pin origin marked before bs tx msg Next Pz))as(_ & End).
exact(stable_pin origin done_ t bs tx msg Exit End).
Qed.

Lemma stable_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(stable_account_reads origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A & PhaseU).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(stable_pin origin u t bs tx msg Same (proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(stable_account_reads origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM (stable_pin origin u mark bs tx msg Entry (proj2 A)))as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(stable_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read (proj2 C))as D.
exact(stable_pin origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem located_optional_stable origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm origin s msg ->stable_warm origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(stable_optional bs pl rows n bo arr tx log builder msg fence first origin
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

exact(stable_warm_trans _ _ _ _ I(stable_warm_interval x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn (proj1 Span) Dom Be Keep)).
Qed.
End Qz2e02.

Module Qz2e03.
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
Import Qz1cb5 Qz226f Qz2702 Qz2275 Qz3 Qz1 Qz436 Qz1ebf Qz1192 Qz946 Qz1aa4 Qz1aaa Qz60f Qz7e Qz1a3 Qzdea Qzd6c Qz5 Qz1181 Qz1d Qz256e Qz2570 Qz2e02.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(function_body guestFn_get_account).
Theorem stable_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start account s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->separated_block_account_key bs key ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm s t msg.
Proof.
intros D start At U P Run Time Floor Addr Range (R & Ix & _ & Links).
assert(Mode:lookup_key s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(key_facts_of_lookup s bs tx key Ix Mode)as(Tx & Bl).

set(Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u /\stable_warm s u msg).
refine(proj2 (returning_account_frame_k input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R (stable_warm_frame s s msg eq_refl)) _ _ _ _ Run)).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(stable_pin s u w bs tx msg Frame Read)).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(stable_warm_trans _ _ _ _ Read(stable_warm_interval u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After (proj1 Span) Dom Byte (fun a _=>Keep a))).
- intros en last rv Here Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(account_block_key_frame_k s en bs key Fr Bl)as Be.
split.
+ exact(proj1(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L _ L)).
+ exact(located_optional_stable s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L Read).
Qed.
End Qz2e03.

Module Qz2e04.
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

Import Qz256e Qz2570 Qz2e02.
Theorem resident_optional_stable origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm origin s msg ->stable_warm origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (fun x=>stable_warm origin x msg) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run Init)).

- intros x y R E I;exact(stable_pin origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
exact(stable_warm_trans _ _ _ _ I (stable_account_mark x y bs pl rows n bo arr tx log builder msg fence first addr R Mx A Mark)).
- intros x y addr v R T Mx Kx A Mark I.
exact(stable_warm_trans _ _ _ _ I (stable_block_mark x y bs pl rows n bo arr tx log builder msg fence first v R Mx Mark)).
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

exact(stable_warm_trans _ _ _ _ I(stable_warm_interval x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn (proj1 Span) Dom Be Keep)).
Qed.
End Qz2e04.

Module Qz2e05.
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
Import Qz1cb5 Qz226f Qz2702 Qz2275 Qz3 Qz1 Qz436 Qz1ebf Qz1192 Qz946 Qz1aa4 Qz1aaa Qz60f Qz7e Qz1a3 Qzdea Qzd6c Qz5 Qz1181 Qz1d Qz256e Qz2570 Qz2e02.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(function_body guestFn_get_account).
Import Qz2e04 Qz24be Qz2041.
Theorem stable_resident_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start account s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")key ->table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
stable_warm s t msg.
Proof.
intros D start At U P Run Time Floor Addr Tx Bl (R & Ix & _ & Links).
set(Tables:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u /\stable_warm s u msg).
refine(proj2 (returning_account_frame_k input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R (stable_warm_frame s s msg eq_refl)) _ _ _ _ Run)).
- intros u w Frame (L & Read).
exact(conj(proj1(peers_frame bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(stable_pin s u w bs tx msg Frame Read)).
- intros u ((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next (Live & Read) F.
pose proof(runtime_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(stable_warm_trans _ _ _ _ Read(stable_warm_interval u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After (proj1 Span) Dom Byte (fun a _=>Keep a))).
- intros en last rv Here Fr Ad (L & Read) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(table_resident_key_frame s en tx 8 20 key Fr Tx)as Te.
pose proof(table_resident_key_frame s en bs 72 20 key Fr Bl)as Be.
split.
+ exact(proj1(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L _ L)).
+ exact(resident_optional_stable s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L Read).
Qed.
End Qz2e05.

Module Qz2e06.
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
Import Qz1cb5 Qz2223 Qz221e Qz22b1 Qz2400 Qz221d Qz2222 Qz24be Qz2272 Qz3 Qz1 Qz2f4 Qz436 Qz31a Qz316 Qz1176 Qz946 Qz5dd Qz60f Qz78e Qz19d Qz7e Qz51 Qzc77 Qz1a3 Qz5 Qz1181 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz256b.
Theorem reserved_account_frames input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot getter s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
Tables s ->has_word s(strlit "addr")ca ->reserved_address_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\relocation_step s t bs tx msg fence first /\record_frame s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\relocation_step s u bs tx msg fence first /\record_frame s u tx msg).
refine(returning_account_frame_k input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(relocation_frame s s bs tx msg fence first eq_refl)(record_frame_data s s tx msg eq_refl))) _ _ _ _ Call).
- intros u w Frame (L & Own & Msg).
split;[exact(indexed_transfer_tables_same_data u w bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(relocation_trans s u w bs tx msg fence first Own (relocation_frame u w bs tx msg fence first Frame))
(record_frame_trans s u w tx msg Msg (record_frame_data u w tx msg Frame))).
- intros u (((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next ((Live & Indexes & Ord & Links) & Own & Msg) F.
pose proof(indexed_table_heap_frame u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(relocation_trans s u w bs tx msg fence first Own (relocation_heap u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(record_frame_trans s u w tx msg Msg (record_frame_heap u w bs pl rows n bo arr tx log builder msg fence first hp Live
(proj1 Post) Before Dom Byte (fun a _=>Keep a))).
- intros en last rv At Fr Ad (L & Own & Msg) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(reserved_address_key_reads en bs tx msg fence first ca (reserved_address_key_keep s en _ _ _ _ _ _ (fun X V=>proj1(Own X V)) Key)
(proj1(proj2 L)))as(Tx & Bl).
destruct(resident_indexed_optional input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia) L Floor (Ad ca Addr) Tx Bl Opt)as(New & Words).
split;[exact New|split].
+ exact(relocation_trans s en last bs tx msg fence first Own (resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L))).
+ exact(record_frame_trans s en last tx msg Msg (proj2(resident_record_frame input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor ca Tx Bl (Ad ca Addr)(proj1 L)))).
Qed.
End Qz2e06.

Module Qz2e07.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz2223 Qz226f Qz221e Qz24bf Qz22b1 Qz24c1 Qz2420 Qz221d Qz2275 Qz2222 Qz1a59 Qz2272 Qz3 Qz1eb6 Qz1 Qz12c7 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz1ec6 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.
Open Scope N_scope.


Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.

Import Qzde9 Qz162 Qz256e Qz2570 Qz256b Qz2e01 Qz2e03 Qz2e05 Qz2e06.
Theorem stable_key_move input ctxt initial k en fin value lower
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
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\stable_warm en fin msg.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ preserves_reservations en x bs tx msg fence first /\stable_warm en x msg).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }

apply(returning_transfer_observed en fin P value M (conj Live (conj (fun X V=>V) (stable_warm_frame en en msg eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Pass & Word).
refine(conj(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+ intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+ exact(stable_warm_trans en x y msg Word (stable_warm_data x y msg (f_equal fst Same) (f_equal snd Same) Domain Byte)).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Pass & Word) Frame Upper _ _.
refine(conj(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+ intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Pass X V))).
+ refine(stable_warm_trans en x y msg Word(stable_warm_heap x y msg hp top Frame _)).
destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
unfold heap_ptr_at in Ptr;rewrite (table_heap_before _ _ _ _ Frame)in Ptr;injection Ptr as <-;lia.
- intros site args Here x body ls rt r y At (Tables & Pass & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/reserved_address_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(reserved_address_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(reserved_address_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).

assert(Out:R y /\preserves_reservations z y bs tx msg fence first /\stable_warm z y msg).
{ destruct Safe as[K|K].
- destruct(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
exact(conj Post(conj Own(stable_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz))).
- destruct(reserved_account_frames input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
destruct(reserved_address_key_reads z bs tx msg fence first key K (proj1(proj2 Tz)))as(Tx & Bl).
exact(conj Post(conj (fun X V=>proj1(Own X V))(stable_resident_getter input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr Tx Bl Tz))). }
destruct Out as(Post & Own & Warm).
exact(conj Post(conj (fun X V=>Own X(Oz X V))(stable_warm_trans en x y msg Word
(stable_warm_trans x z y msg (stable_warm_frame x z msg eq_refl) Warm)))).
- intros u last rv Seen (Ready & Pass & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/reserved_address_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/reserved_address_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(reserved_address_key_keep en u _ _ _ _ _ _ Pass K)]. }
destruct(warm_key_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Own & Upper).

exact(conj New(conj (fun X V=>Own X(Pass X V))(stable_warm_trans en u last msg Word Upper))).
Qed.
End Qz2e07.

Module Qz2e08.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1aa4 Qz1ec7 Qzdb Qze5 Qz2e4 Qzd8a Qz2ee Qz1ec8 Qz1b33 Qz1c1 Qz12c7 Qz4ac Qz1ec9 Qz9b7 Qz51.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz50 Qz12b5 Qz1177 Qzdf8.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call caller(strlit "move_ether")args body ls rt ->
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
Import Qz227b Qz1f46 Qzd6b.

Import Qz256e Qz2df7 Qz1ed0.

Import Qz256b Qz2e07 Qz2df9 Qz2df1 Qz1a59 Qz2221 Qzd6c Qzdea Qzf0b Qz162.
Lemma stable_other_reservations {F}(x y:state 64 F)bs tx msg fence first owns fence' first' other:
stable_warm x y msg ->preserves_reservations x y bs tx msg fence first ->
runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning x bs tx msg fence' first' other ->
runtime_tables_owning y bs tx msg fence' first' other.
Proof.
intros (_ & _ & _ & Cov) Rel(hp & _ & _ & _ & Ptr & _ & _ & _ & T & Fm & M & B & _) X.
pose proof X as(h & _ & _ & _ & H & _ & _ & _ & T' & Fm' & M' & B' & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(Cov hp Ptr)as(stop & Stop & Span & _).
pose proof(reservation_rebase x bs tx msg fence' first' other fence first hp X Ptr T Fm M B)as Y.
exact(reservation_rebase y bs tx msg fence first other fence' first' stop (Rel other Y) Stop T' Fm' M' ltac:(lia)).
Qed.
Theorem stable_key_root input ctxt s0 k lower en ev msg site args x ls rt rv y
bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue en ->active_child en ev ->frame_record ev ->
gas_cell en ev 112=panSem.Word msg ->address_index_rows en msg ->
calls_here site(strlit "move_ether")args ->reached prologue en site x ->
Qz7e.entry_call x(strlit "move_ether")args move ls rt ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
stable_warm x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(initialized_address_index_rows input ctxt s0 k en msg D Pro Index)
as(block & pl' & rows' & n' & bo' & arr' & transaction & journal & builder' & fence' & first' & sender & recipient &
Live & Sponge & From & To & SR & RR & Order & Buffer & Before & After & Journal & Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en x site args move ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en x site args move ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(_ & Same & Sender & Recipient).
set(m:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs x=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(J:FLOOKUP(globals m)(strlit "journal")=Some(ValWord journal))by(now rewrite G).
assert(Buf:FLOOKUP(globals m)sk_key=Some(ValWord(block_key_address block)))by(now rewrite G).
assert(Cap':FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(now rewrite G).

assert(Lift:forall key,separated_block_account_key block key \/reserved_address_key en block transaction msg fence' first' key ->
separated_block_account_key block key \/reserved_address_key m block transaction msg fence' first' key).
{ intros key [K|K];[now left|right;refine(reserved_address_key_keep en m _ _ _ _ _ _ _ K)].
intros X H;exact(owning_data_same en m _ _ _ _ _ X H Same Dom (reached_byte_order _ _ _ _ Visit)). }
destruct(stable_key_move input ctxt s0 k m y rv lower block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' sender recipient D At Initial U P Run T Sponge Sender Recipient (Lift _ SR)(Lift _ RR) Order Buf Before After J Cap')as(_ & Pass & Warm).
pose proof(proj1 Initial)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & Tx & _).
pose proof Original as(hp & _ & _ & _ & H & A & L & _ & _ & _ & _ & _ & B0 & Tx0 & _).
change(globals m)with(globals x)in B,Tx;rewrite B0 in B;rewrite Tx0 in Tx;injection B as <-;injection Tx as <-.

split.
- refine(stable_other_reservations m y bs tx msg fence' first'
(message_table_regions bs pl' rows' n' bo' arr' tx journal builder' fence' first') fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Warm Pass (proj1 Initial) _).
exact(runtime_message_frame x m _ _ _ _ _ _ _ _ _ _ _ _ hp hp Original H H A (conj(N.le_refl _)L)
eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)).

- exact(stable_warm_trans x m y msg (stable_warm_data x m msg eq_refl eq_refl eq_refl eq_refl) Warm).
Qed.
End Qz2e08.

Module Qz2e09.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Import Qz2df4 Qz1b2a Qz1fed.
Import Qz2df5 Qz2df6 Qz2df8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2df9 Qz2e08 Qz256e.
End Qz2e09.

Module Qz2e0a.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz60f Qz5f2 Qz5f Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qzdb Qz46c Qz4d0 Qz6d7 Qz1 Qz46 Qz2a3 Qz196 Qz4ba Qz2ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qze5 Qz2b4.
Definition opened_child_layout {F}(t:state 64 F) child:=
frame_record child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import Qzeac Qzdb Qzd8a.
Theorem opened_root_pointer input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start root_open x ->
Qz7e.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall m,has_word x(strlit "msg")m ->
gas_cell t child 112=panSem.Word m /\w2n m+176<=scratchStart /\
active_child t child /\exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1d.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[msg ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & msg & Arg & Msg).
destruct(timed_root_message start x msg C Site Arg)as(proc & Clock & At & Ptr & _).
assert(Ord:clock en<=clock x)by(unfold en;cbn [clock set_locals dec_clock set_clock];lia).
pose proof(process_message_extent start proc msg (lower+1) M (paired_earlier_constructors start (lower+1) M B U P)
ltac:(lia) At Ptr)as Extent.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
intros m Mx;unfold has_word in Mx,Arg;rewrite Mx in Arg;injection Arg as <-.
destruct(heap_message_record_layout en t parent (n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)
as(ev & rec & E & Active & Current & Gap & Cells & Value & _).
injection E as <-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End Qz2e0a.

Module Qz2e0b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz13b1 Qzd8a Qzee3 Qz4eb Qz4b1 Qz2e4 Qz22 Qz1a3 Qz31c Qz60f Qz5f Qz946.

Import Qz2a3 Qz4c6 Qz1b26 Qz1b1d Qz1965 Qz1b25 Qz1b27 Qz1b29 Qz11e4 Qz9e0 Qz1b2a Qze59 Qz6de Qz6c3 Qz6c2 Qz6c4 Qz6bb Qz6d8 Qz4ab Qzeab Qz7e Qz31f Qz4b5 Qz46 Qz437 Qzee2 Qz45f Qz51.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fed Qz1ffd Qz1fcf.

Import Qz1779 Qz2c9 Qz6d7 Qz2e0a Qz4b9 Qz469 Qzef9 Qz10 Qzc Qz150.

Import Qz4b Qz256b Qz2df9 Qz1176 Qzde9 Qz162 Qz2222 Qzdf8 Qz1181 Qz1ebf Qz50.
Lemma address_rows_copy {F}(s en:state 64 F)msg:
globals en=globals s ->memaddrs en=memaddrs s ->be en=be s ->
(forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->
address_index_rows s msg ->address_index_rows en msg.
Proof.
intros G D B Keep (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & recipient &
(R & Ix & Fl & Links) & J & From & To & SR & RR).
pose proof R as(hp & old & fresh & warm & Ptr & A & Limit & _ & _ & _ & Mf & Fh & _).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n heap_limit)with scratchStart in Limit;lia. }
assert(Lift:forall key,separated_block_account_key bs key \/reserved_address_key s bs tx msg fence first key ->
separated_block_account_key bs key \/reserved_address_key en bs tx msg fence first key).
{ intros key [K|K];[now left|right;refine(reserved_address_key_keep s en _ _ _ _ _ _ _ K)].
intros X H;exact(proj1(relocation_heap s en bs tx msg fence first hp hp Frame X H)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,recipient.
refine(conj(indexed_table_heap_frame s en bs pl rows n bo arr tx log builder msg fence first hp hp R Ix Fl Links Frame)
(conj _ (conj _ (conj _ (conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold gas_cell;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- unfold gas_cell;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qz2e0b.

Module Qz2e0c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Import Qz2df4 Qz1b2a Qz1fed.
Import Qz2df5 Qz2df6 Qz2df8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2df9 Qz2e08 Qz256e.
Import Qz2e09 Qz2e0b Qz1c8 Qzdf8.
End Qz2e0c.

Module Qz2e0d.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Import Qz2df4 Qz1b2a Qz1fed.
Import Qz2df5 Qz2df6 Qz2df8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2df9 Qz2e08 Qz256e.
Import Qz2e09 Qz2e0b Qz1c8 Qzdf8.
Import Qz4bd Qz45b Qz6c1 Qz4b3 Qz464 Qz52 Qz38f Qz466 Qz461 Qz6cc Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Import Qz13b1 Qzd8a Qzee3 Qz4eb Qz4b1 Qz2e4 Qz22 Qz1a3 Qz31c Qz60f Qz5f Qz946.

Import Qz2a3 Qz4c6 Qz1b26 Qz1b1d Qz1965 Qz1b25 Qz1b27 Qz1b29 Qz11e4 Qz9e0 Qz1b2a Qze59 Qz6de Qz6c3 Qz6c2 Qz6c4 Qz6bb Qz6d8 Qz4ab Qzeab Qz7e Qz31f Qz4b5 Qz46 Qz437 Qzee2 Qz45f Qz51.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fed Qz1ffd Qz1fcf.

Import Qz1779 Qz2c9 Qz6d7 Qz2e0a Qz4b9 Qz469 Qzef9 Qz10 Qzc Qz150.

Import Qz2e0c.
End Qz2e0d.

Module Qz2e0e.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Import Qz2df4 Qz1b2a Qz1fed.
Import Qz2df5 Qz2df6 Qz2df8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2df9 Qz2e08 Qz256e.
Import Qz2e09 Qz2e0b Qz1c8 Qzdf8.
Import Qz4bd Qz45b Qz6c1 Qz4b3 Qz464 Qz52 Qz38f Qz466 Qz461 Qz6cc Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Import Qz13b1 Qzd8a Qzee3 Qz4eb Qz4b1 Qz2e4 Qz22 Qz1a3 Qz31c Qz60f Qz5f Qz946.

Import Qz2a3 Qz4c6 Qz1b26 Qz1b1d Qz1965 Qz1b25 Qz1b27 Qz1b29 Qz11e4 Qz9e0 Qz1b2a Qze59 Qz6de Qz6c3 Qz6c2 Qz6c4 Qz6bb Qz6d8 Qz4ab Qzeab Qz7e Qz31f Qz4b5 Qz46 Qz437 Qzee2 Qz45f Qz51.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fed Qz1ffd Qz1fcf.

Import Qz1779 Qz2c9 Qz6d7 Qz2e0a Qz4b9 Qz469 Qzef9 Qz10 Qzc Qz150.

Import Qz2e0c.
Import Qz2e0d Qz2ce7 Qz743.
End Qz2e0e.

Module Qz2e0f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Import Qz2df4 Qz1b2a Qz1fed.
Import Qz2df5 Qz2df6 Qz2df8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2df9 Qz2e08 Qz256e.
Import Qz2e09 Qz2e0b Qz1c8 Qzdf8.
Import Qz4bd Qz45b Qz6c1 Qz4b3 Qz464 Qz52 Qz38f Qz466 Qz461 Qz6cc Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Import Qz13b1 Qzd8a Qzee3 Qz4eb Qz4b1 Qz2e4 Qz22 Qz1a3 Qz31c Qz60f Qz5f Qz946.

Import Qz2a3 Qz4c6 Qz1b26 Qz1b1d Qz1965 Qz1b25 Qz1b27 Qz1b29 Qz11e4 Qz9e0 Qz1b2a Qze59 Qz6de Qz6c3 Qz6c2 Qz6c4 Qz6bb Qz6d8 Qz4ab Qzeab Qz7e Qz31f Qz4b5 Qz46 Qz437 Qzee2 Qz45f Qz51.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fed Qz1ffd Qz1fcf.

Import Qz1779 Qz2c9 Qz6d7 Qz2e0a Qz4b9 Qz469 Qzef9 Qz10 Qzc Qz150.

Import Qz2e0c.
Import Qz2e0d Qz2ce7 Qz743.
Import Qz2e0e.
End Qz2e0f.

Module Qz2e10.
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
Import Qz21c2 Qz22b0 Qz1a59 Qzdb Qz16f4 Qz1ebf Qz17c6 Qz115a Qzefa Qz1a5a Qz2041 Qzd6c Qzf0b Qz9fd Qz6b0 Qz162 Qzd66 Qz889.
Open Scope N_scope.





Import Qzdea Qz9f7 Qz256b Qz66d Qz67e Qz67b Qz1fe9.
Lemma owned_address_reservation {F}(s:state 64 F)bs tx msg fence first addr owns:
aligned 3 addr ->owned_query 20 owns addr ->runtime_tables_owning s bs tx msg fence first owns ->
reserved_address_key s bs tx msg fence first addr.
Proof.
intros Al (Size & Cover)(hp & old & fresh & warm & Ptr & A & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tx & W & Gr & ND & Bounds).
split;[exact Al|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
assert(Lane:forall j,j<20 ->j mod 8=0 ->
exists b len,owns b len /\w2n b<=w2n addr+j /\w2n addr+j+8<=w2n b+len).
{ intros j J Mod.
destruct(Cover _ (ex_intro _ j (conj J eq_refl)))as(b & len & O & L & H).
exists b,len;split;[exact O|].
rewrite(query_cell_address addr 20 j Size J)in L,H.
pose proof(N.div_mod (w2n addr) 8 ltac:(discriminate)).
pose proof(N.div_mod j 8 ltac:(discriminate)).
pose proof(N.div_mod (w2n addr+j) 8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n addr+j) 8 ltac:(discriminate));lia. }
destruct(Lane 0 ltac:(lia) eq_refl)as(b0 & l0 & O0 & L0 & H0).
destruct(Lane 8 ltac:(lia) eq_refl)as(b1 & l1 & O1 & L1 & H1).
destruct(Lane 16 ltac:(lia) eq_refl)as(b2 & l2 & O2 & L2 & H2).
exists (fun p len=>p=addr /\len=24);split;[|auto].
exists hp,old,fresh,warm.
refine(conj Ptr(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tx(conj W(conj _ (conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & Apart);split;[exact R|].
intros b len c k [-> ->] Seg.
pose proof(Apart _ _ c k O0 Seg);pose proof(Apart _ _ c k O1 Seg);pose proof(Apart _ _ c k O2 Seg).
destruct R as(Base & _ & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide c k Seg)as(_ & SizeK & _).
unfold segment_apart in *;lia.
- intros b len [-> ->];pose proof(Bounds _ _ O0);pose proof(Bounds _ _ O2);lia.
Qed.
End Qz2e10.

Module Qz2e11.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Import Qz2df4 Qz1b2a Qz1fed.
Import Qz2df5 Qz2df6 Qz2df8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2df9 Qz2e08 Qz256e.
Import Qz2e09 Qz2e0b Qz1c8 Qzdf8.
Import Qz4bd Qz45b Qz6c1 Qz4b3 Qz464 Qz52 Qz38f Qz466 Qz461 Qz6cc Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Import Qz13b1 Qzd8a Qzee3 Qz4eb Qz4b1 Qz2e4 Qz22 Qz1a3 Qz31c Qz60f Qz5f Qz946.

Import Qz2a3 Qz4c6 Qz1b26 Qz1b1d Qz1965 Qz1b25 Qz1b27 Qz1b29 Qz11e4 Qz9e0 Qz1b2a Qze59 Qz6de Qz6c3 Qz6c2 Qz6c4 Qz6bb Qz6d8 Qz4ab Qzeab Qz7e Qz31f Qz4b5 Qz46 Qz437 Qzee2 Qz45f Qz51.


(* The depth_prepare helper calls keep the message pointer ev+112 (callback of depth_prepare_outcome_keeps_log_cell). *)
Import Qz1fed Qz1ffd Qz1fcf.

Import Qz1779 Qz2c9 Qz6d7 Qz2e0a Qz4b9 Qz469 Qzef9 Qz10 Qzc Qz150.

Import Qz2e0c.
Import Qz2e0d Qz2ce7 Qz743.
Import Qz2e0e.

Import alignment.
Import Qz2e0f Qz2e10 Qz2df1 Qz1fea Qz889 Qz1175 Qz1173 Qz1158 Qz162.
End Qz2e11.

Module Qz2e12.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qz3 Qzf66 Qz1 Qz4b5 Qze5 Qz31c Qz1158 Qz2ddf Qz2e11 Qz4be Qzf1e Qzf23 Qz743 Qz4d2 Qz2a3 Qz4d1 Qz38f Qz2ee Qzef9 Qzecc Qz31f Qz7e Qz461 Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2df9 Qz1175 Qz1173 Qz889.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz189c.
End Qz2e12.

Module Qz2e13.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qz3 Qzf66 Qz1 Qz4b5 Qze5 Qz31c Qz1158 Qz2ddf Qz2e11 Qz4be Qzf1e Qzf23 Qz743 Qz4d2 Qz2a3 Qz4d1 Qz38f Qz2ee Qzef9 Qzecc Qz31f Qz7e Qz461 Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2df9 Qz1175 Qz1173 Qz889.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz189c.

Import Qz2e12 Qz751 Qz2dd3.

Import Qz17 Qz22 Qz2dd1 Qz437 Qz60f.
Definition admission_index_step (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs /\(caller_table_links m ->caller_table_links env).
End Qz2e13.

Module Qz2e14.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import SourceAllocation.

Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz60f Qz2c4 Qz7e Qz5 Qz22 Qz2f0.
Import Qze5 Qz2a3 Qzd8a Qz1a3 Qz1c6 Qzf Qzf43.
Import Qz13c1 Qz31c Qz1ecd Qz1b2a Qz1fed Qz13a5.
Import Qz1f46 Qz131 Qz1c8 Qz5f2 Qzf4e.
Import Qz1ace Qz2082 Qz2083 Qz2e13.
Import Qz2c73 Qz2dde Qz1a81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* Clause 1 of rollback_heads_from at one cut, from the timed driver-head package. *)
Theorem rows_from_warm_head (start:state 64 HostMemory.HostMemory) cut:
bb_aw_head start(cut+1) ->
forall head pre child,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->active_child(dec_clock pre)child ->nested_child_rows(dec_clock pre)child.
Proof.
intros Warm head pre child At Past On Time Ev.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head pre Past))as Ck.
destruct(Warm head At ltac:(lia))as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
exact(active_warm_rows bs pl rows n bo arr tx log builder msg fence first (dec_clock pre) child Ev
(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head (cut+1) Mh Seed Fin Oth pre Past On Time)).
Qed.
(* Dependencies: each premise after the pair history is a separate conjunct of structural_catalog_inputs_loop, except
   prepared_authorizations and timed_package_residuals64. *)
End Qz2e14.

Module Qz2e15.
Import Lia.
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

Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.





Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import panSem.
Import Qzdb Qz1c6 Qzf Qz50 Qz1d Qz5 Qz17.
Import Qze5 Qz46 Qzd8a Qz2a3 Qz7e Qz19d Qz1a3.
Import Qz2c4 Qz5f2 Qz34d Qz516 Qzf47 Qzf4e Qzf4c.
Import Qz1c8 Qzf4d Qz865 Qz869 Qz22 Qz437 Qz60f.
Import Qz4b Qz2f0 Qz94a Qz93b Qz44d Qz34b Qz31c.
Import Qz843 Qz13ad Qz13be Qz1b Qz131 Qz2fe.
Import Qz13a5 Qz1a82 Qz21ec Qz1919 Qz18 Qz2c3.
Import Qzfc Qz2083 Qz2e14 Qz1a81.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
(* Entering the body of a call, or its handler, takes a tick. *)
Lemma call_takes_tick {F}p(s:state 64 F)q u:child_run p s q u ->forall kind f args,p=panLang.Call kind f args ->clock u+1<=clock s.
Proof.
intros R kind0 f0 args0 E.
destruct R as[| | | |kind f args s body ls rt Ent| | | |dst tag key h f args s body ls rt exn u sh Ent Run Shape Eq Valid| ];try discriminate E.
- pose proof Ent as(vs & Get & Look & Tick);change(clock s-1+1<=clock s);lia.
- pose proof Ent as(vs & Get & Look & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock u<=clock s-1)in Le;change(clock u+1<=clock s);lia.
Qed.
(* Two ticks separate a driver head from the finish it enters, one for the loop and one for the call. So a finish that starts at
   the cut is covered by the head facts above the cut. *)
Theorem head_finish_record_next input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(lower+1) ->executing_frame_records start ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start Qz34d.finish_body fin ->lower<=clock fin ->
exists ev rec,active_child fin ev /\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\
saved_words_check(load_table(memory fin)rec 48)(load_table(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(finish_iteration_origin start fin C Site)as(head & pre & call & AtHead & Prefix & On & Route & Edge & Fin).
assert(Loop:reached driver head frame_loop pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply reaches_frame_loop|].
destruct(frame_loop_enter a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S (or_introl eq_refl))]. }
destruct(frame_loop_enter pre On)as(w & G & Nz & Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _ (route_reaches _ _ _ _ _ Route) Edge)as Inside.
pose proof(path_clock_bound _ _ _ _ Inside)as Clock;pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Route))as Site0;change(clock call<=clock pre-1)in Site0.
pose proof(call_takes_tick _ _ _ _ Edge _ _ _ eq_refl)as Two.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev & rec & Ev & Cur & Fr & Lo & Gap & Valid).
pose proof(path_code _ _ C _ _ Iter)as Ci.
assert(EvFin:active_child fin ev)by exact(eq_trans(finish_entry_current_key _ _ _ (or_introl eq_refl) Ci Inside) Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(finish_entry_current_record _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->gas_cell fin rec off=gas_cell pre rec off).
{ intros off Small;destruct(classic(unchanged_epilogue_entry(dec_clock pre)))as[Clean|Dirty].
- pose proof(clean_nested_finish_frame (dec_clock pre)call fin Ci Route Fin Clean)as E.
change(gas_cell(state_frame fin)rec off=gas_cell(state_frame(dec_clock pre))rec off);now rewrite E.
- apply(head_cell_at_prefix input ctxt s0 k(lower+1)head pre call fin rec off D Layout AtHead Prefix On ltac:(lia) Iter Route Edge Cur Dirty).
intros _;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(reached_finish_kind _ _ _ C Site CurFin)as(kind & Kind & NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold load_table in *;change(saved_words_check(theWord(gas_cell fin rec 48))(theWord(gas_cell fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
(* The family is asked for at the clock where the releases are known, not one below it. *)
Theorem next_heads_supply_pairs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
output_pair_checks start ->(forall lower,unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->rollback_heads_from start(lower+1)) ->executing_frame_records start ->checked_live_saved_pairs start.
Proof.
intros D start Out Layout Records tag s Live Site U P;destruct tag.
- exact(Out _ _ (or_introl eq_refl) Site U P).
- exact(Out _ _ (or_intror eq_refl) Site U P).
- apply reflected_pair_order_complete;intros sp fp S Fm.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(finish_entry_timed_pair start s sp fp C Site(pair_at_input _ _ _ _ S Fm))as(fin & r & At & T & Rc & M48 & M56).
destruct(head_finish_record_next input ctxt s0 k (clock s) fin D (Layout (clock s) U P) Records U P At T)as(ev & rec & _ & Cur & _ & Valid).
rewrite Cur in Rc;injection Rc as <-.
change(saved_words_check(theWord(gas_cell fin rec 48))(theWord(gas_cell fin rec 56))=true)in Valid.
rewrite M48,M56 in Valid;exact(saved_words_valid sp fp Valid).
- contradiction Live;reflexivity.
Qed.
(* What the descent keeps at a cut when the releases are known only above it. *)
Definition rollback_heads_above (start:T)(cut:N):Prop:=
bb_aw_head start(cut+1) /\rollback_heads_from start(cut+1) /\clean_creation_effects start cut.
(* At the cut 0 this is the old statement. A head with one tick left cannot finish its epilogue. *)
Theorem heads_from_above_zero (start:T):
code start=guest_table ->rollback_heads_above start 0 ->rollback_heads_from start 0.
Proof.
intros C(Warm & (_ & Replay & _) & Made);split;[exact(rows_from_warm_head start 0 Warm)|split;[|exact Made]].
intros head pre site fin child H P On Time Route Fs Fin Ev Need.
destruct(N.le_gt_cases (0+1+1)(clock pre))as[Late|Low];[exact(Replay head pre site fin child H P On Late Route Fs Fin Ev Need)|exfalso].
assert(Loop:reached driver head frame_loop pre).
{ clear - P;induction P as[|a b P IH E S];[apply reaches_frame_loop|].
destruct(frame_loop_enter a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S (or_introl eq_refl))]. }
pose proof(path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ H Loop))as Cp.
destruct(finish_route_epilogue(dec_clock pre)site Cp Route)as(mid & ep & Step & _ & Run & _).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock mid<=clock pre-1)in Le.
apply(normal_call_has_clock _ _ _ _ _ Run);lia.
Qed.
(* The two facts that the certificate takes from the family, in the form it uses now. *)
Theorem above_heads_supply_inputs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
output_pair_checks start ->
(forall lower,unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->rollback_heads_above start lower) ->
executing_frame_records start ->checked_live_saved_pairs start /\rollback_heads_from start 0.
Proof.
intros D start Out Timed Records.
pose proof(next_heads_supply_pairs input ctxt s0 k D Out (fun lower U P=>proj1(proj2(Timed lower U P))) Records)as Pairs;split;[exact Pairs|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Pairs))as[U P].
destruct(narrow_pair_history Qz1d.entry_call start 0 1 ltac:(lia) U P)as(U1 & P1).
exact(heads_from_above_zero start (proj1 M) (Timed 0 U1 P1)).
Qed.
End Qz2e15.

Module Qz2e16.
Import Qz1416.
Import Qz2e15 Qz94a.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6de Qz451 Qz94a Qz8cd Qz831 Qze9 Qz93a.
Open Scope N_scope.

Import Qz984.
Import Qz986 Qz437 Qz865 Qz62f Qz5f Qz1c6 Qz91d Qz886 Qz8a1 Qz8bf Qz870 Qz8ab Qz8b5.

Import Qz1223 Qz1222 Qz1100 Qz84d Qz850 Qz60f Qz1a3 Qz2a3 Qz2f0.
Import Qz1224 Qz2e3 Qz251 Qz2cd.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import Qz13b7 Qz13be Qz13bf.
Import Qz1415 Qz2d3 Qz10d0.
Import Lia.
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
Import SourceSemantics Parameters.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Qz1d Qz5 Qze5 Qzd8a Qz2a3 Qz7e Qz19d.
Import Qz1a3 Qz1c6 Qz2c4 Qzf Qz5f2 Qz34d Qz516.
Import Qzf47 Qzf4e Qz60f Qz2f0 Qz31c Qz13ad Qz13be.
Import Qz13a5 Qz1a82 Qz1a81 Qz21ec.
Open Scope N_scope.

Open Scope N_scope.

Import Qz1c6 Qzf Qzd8a Qz34d Qzf47 Qze5 Qzf43 Qz352 Qz4be Qz7e Qz1a3 Qz21ec Qz1a81.
Lemma timed_finish_cursor input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
executing_frame_records start ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start Qz34d.finish_body fin ->lower<=clock fin ->
exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start Records U P Site T.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(finish_iteration_origin start fin C Site)as(head & pre & call & AtHead & Prefix & On & Route & Edge & Fin).
assert(Loop:reached driver head frame_loop pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply reaches_frame_loop|].
destruct(frame_loop_enter a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S (or_introl eq_refl))]. }
destruct(frame_loop_enter pre On)as(w & G & Nz & Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _ (route_reaches _ _ _ _ _ Route) Edge)as Inside.
pose proof(path_clock_bound _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev & rec & Ev & Cur & Fr & Lo & Gap & Valid).
pose proof(path_code _ _ C _ _ Iter)as Ci.
assert(EvFin:active_child fin ev)by exact(eq_trans(finish_entry_current_key _ _ _ (or_introl eq_refl) Ci Inside) Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(finish_entry_current_record _ _ Ci Inside)Cur).
exists rec;exact(conj CurFin Lo).
Qed.
End Qz2e16.

Module Qz2e17.
Import Qz1416.
Import Qz2e15 Qz94a.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6de Qz451 Qz94a Qz8cd Qz831 Qze9 Qz93a.
Open Scope N_scope.

Import Qz984.
Import Qz986 Qz437 Qz865 Qz62f Qz5f Qz1c6 Qz91d Qz886 Qz8a1 Qz8bf Qz870 Qz8ab Qz8b5.

Import Qz1223 Qz1222 Qz1100 Qz84d Qz850 Qz60f Qz1a3 Qz2a3 Qz2f0.
Import Qz1224 Qz2e3 Qz251 Qz2cd.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import Qz13b7 Qz13be Qz13bf.
Import Qz1415 Qz2d3 Qz10d0.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Qz1d Qz5 Qze5 Qzd8a Qz2a3 Qz7e Qz19d.
Import Qz1a3 Qz1c6 Qz2c4 Qzf Qz5f2 Qz34d Qz516.
Import Qzf47 Qzf4e Qz60f Qz2f0 Qz31c Qz13ad Qz13be.
Import Qz13a5 Qz1a82 Qz1a81 Qz21ec.
Open Scope N_scope.
Open Scope N_scope.
Import Qz1c6 Qzf Qzd8a Qz34d Qzf47 Qze5 Qzf43 Qz352 Qz4be Qz7e Qz1a3 Qz21ec Qz1a81.
Import Qz2e16.
Import Qz1fd4 Qz463.

(** Facts about the initial state of every covered input whose request passes
    the first checks.  The other inputs end before the block is executed. *)
Definition covered_starts (P:_ ->_ ->_ ->_ ->Prop):Prop:=
forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> request_start input=18 ->payload_start input=62 ->le64 input 474<=200000000 ->guest_input_length input<=134217712 ->
forall ctxt s0 k res t, decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(Qz1d.entry_call,set_clock k s0)=(res,t) ->source_outcome res out -> P input ctxt s0 k.

(** The premise of slot_timed_grant_certificate. *)
Definition start_premises credit (_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory) k:Prop:=
let start:=set_clock k s0 in let root:=Qz1d.entry_call in
timed_credit_bound start credit /\output_pair_checks start /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->executing_record_steps start(lower+1)) /\
(checked_live_saved_pairs start ->bounded_spill_transitions root start credit) /\
(forall b,reached root start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) /\
array_slots_at_builders start /\(checked_live_saved_pairs start ->withdrawal_prefix_frame start) /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->rollback_heads_above start lower).

(** The conclusion of the overlay.  The number only names the old theorem. *)
Definition Indexed (_:N):Prop:=covered_starts(start_premises word_root_cap).

Theorem slot_timed_grant_indexed credit score:
quote_grant_score credit=Some score ->
(forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> request_start input=18 ->payload_start input=62 ->le64 input 474<=200000000 ->guest_input_length input<=134217712 ->
forall ctxt s0 k res t, decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(Qz1d.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->
let start:=set_clock k s0 in let root:=Qz1d.entry_call in
timed_credit_bound start credit /\output_pair_checks start /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->executing_record_steps start(lower+1)) /\
(checked_live_saved_pairs start ->bounded_spill_transitions root start credit) /\
(forall b,reached root start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) /\
array_slots_at_builders start /\(checked_live_saved_pairs start ->withdrawal_prefix_frame start) /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->rollback_heads_above start lower)) ->
covered_starts(start_premises credit).
Proof. intros _ Producer;exact Producer. Qed.
End Qz2e17.

Module Qz2e18.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qz1dc Qz1dd Qz1df Qz10 Qzc Qz1d Qz1de Qz22 Qz5 Qzf9 Qz22e Qze9.
Import Qz1fd4 Qz22f.
Open Scope N_scope.

(** The covered inputs of the challenge, with a bound on the source run. *)
Definition covered_runs (P:_ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> P input out.
Definition covered_work work : Prop := covered_runs (fun input out=>input_work_budget input out work).



(** The number k names a bound on the source work through the old prices.  No
    certificate at k is claimed, so the prices of the backend stay open. *)
Definition Indexed (k:N) : Prop := exists work,half_native work=k /\ covered_work work.

(** Same premise as half_native_certificate. *)



(** Reading the bound back. *)




Lemma work_budget_mono input out v w : v<=w -> input_work_budget input out v -> input_work_budget input out w.
Proof.
intros le bound ctxt s0 k res t work D I E O W.
exact (N.le_trans _ _ _ (bound ctxt s0 k res t work D I E O W) le).
Qed.



(** The two bounds behind the present score. *)













(** The last step, for any prices: a backend turns a bound on the source run
    into a certificate at its own price of that bound. *)


Definition backend_at_work (price:N->N) : Prop := forall work,covered_work work ->
Certificate (with_budget baselineSubmission (price work)) (finite (price work)).





(** The old prices are one instance. *)
End Qz2e18.

Module Qz2e19.
Import Qz1416.
Import Qz2e15 Qz94a.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6de Qz451 Qz94a Qz8cd Qz831 Qze9 Qz93a.
Open Scope N_scope.

Import Qz984.
Import Qz986 Qz437 Qz865 Qz62f Qz5f Qz1c6 Qz91d Qz886 Qz8a1 Qz8bf Qz870 Qz8ab Qz8b5.

Import Qz1223 Qz1222 Qz1100 Qz84d Qz850 Qz60f Qz1a3 Qz2a3 Qz2f0.
Import Qz1224 Qz2e3 Qz251 Qz2cd.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import Qz13b7 Qz13be Qz13bf.
Import Qz1415 Qz2d3 Qz10d0.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Qz1d Qz5 Qze5 Qzd8a Qz2a3 Qz7e Qz19d.
Import Qz1a3 Qz1c6 Qz2c4 Qzf Qz5f2 Qz34d Qz516.
Import Qzf47 Qzf4e Qz60f Qz2f0 Qz31c Qz13ad Qz13be.
Import Qz13a5 Qz1a82 Qz1a81 Qz21ec.
Open Scope N_scope.
Open Scope N_scope.
Import Qz1c6 Qzf Qzd8a Qz34d Qzf47 Qze5 Qzf43 Qz352 Qz4be Qz7e Qz1a3 Qz21ec Qz1a81.
Import Qz2e16.
Import Qz1fd4 Qz463 Qz2e17 Qz16a.
(** Facts about the initial state of every covered input that passes
    the first checks. *)
Lemma covered_map (P Q:_ ->_ ->_ ->_ ->Prop):(forall input ctxt s0 k,P input ctxt s0 k ->Q input ctxt s0 k) ->covered_starts P ->covered_starts Q.
Proof. intros Step H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact(Step _ _ _ _(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)). Qed.
Lemma covered_both (P Q:_ ->_ ->_ ->_ ->Prop):covered_starts P ->covered_starts Q ->covered_starts(fun input ctxt s0 k=>P input ctxt s0 k /\Q input ctxt s0 k).
Proof. intros A B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;split;[exact(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)|exact(B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)]. Qed.
Definition start_setup (input:InputBlob) ctxt (s0:state 64 HostMemory.HostMemory) (k:N):Prop:=
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0.
Lemma covered_setup:covered_starts start_setup.
Proof. intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact D. Qed.

(** Gas credit and spill steps of the frame loop, saved pairs, the layout of
    the decoder, and the present bounds on mpt_set, mpt_root, htab_truncate. *)
Definition start_facts (_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory) k:Prop:=
let start:=set_clock k s0 in let root:=Qz1d.entry_call in
mapped start /\checked_live_saved_pairs start /\witness_setters_owned start /\state_root_disjoint_pools start /\
spill_transitions root start /\
(forall h,reached root start(function_body guestFn_run_frames)h ->mapped h ->exists n,gas_potential h n /\n<=word_root_cap) /\
reached_budget root start (function_body guestFn_mpt_set) running_set_price /\
reached_budget root start (function_body guestFn_mpt_root) unit_root_price /\
reached_budget root start (function_body guestFn_htab_truncate) (8+truncate_cost(2^64)) /\
(forall u,reached root start (function_body guestFn_decode_witness_to_mpt) u ->mapped u ->guest_arenas u).
End Qz2e19.

Module Qz2e1a.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6ed Qz814.
Import Qz10 Qzc Qz1df Qz5 Qz3 Qz17 Qz7e Qz22 Qz1d9 Qz1da Qz1db Qz1ce Qz22f Qz230 Qz235 Qz7ad Qz1c7 Qz240 Qz244.
Import Qz2e18 Qz2e17 Qz2e19.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

(** * The work bound of the source run, put together from separate phases.
    A price table gives one number to each phase; `phase_ok` says that the
    number is a bound.  One phase is replaced by `replace_phase`. *)

(** Facts about the initial state of every covered input, rejected or not. *)
Definition all_starts (P:state 64 HostMemory ->Prop):Prop:=
covered_runs(fun input out=>forall ctxt s0 k res t, decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(Qz1d.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->P(set_clock k s0)).
(** A bound for every run of p reached from the entry. *)
Definition covered_budget p n:Prop:=covered_starts(fun _ _ s0 k=>reached_budget Qz1d.entry_call (set_clock k s0) p n).

Inductive phase:=
| Oversized (* whole run when the input is longer than the buffer *)
| Main (* main without the next two *)
| Merkle (* htr_new_payload_request *)
| Attempt (* run_attempt without the next three *)
| Init (* state_init *)
| Header (* payload_header *)
| Block (* execute_block without the phases below *)
| Transactions (* the loop over the transactions *)
| PayloadTrie (* one call of build_mpt_indexed in the block *)
| SystemCall (* process_unchecked_system_transaction *)
| Withdrawals (* process_withdrawals *)
| Requests (* process_general_purpose_requests *)
| AccessList (* build_block_access_list_rlp *)
| AccessCheck (* validate_block_access_list_gas_limit *)
| StateRoot. (* compute_state_root *)
Definition prices:=phase ->N.
Definition same_phase (a b:phase):bool:=match a,b with
| Oversized,Oversized|Main,Main|Merkle,Merkle|Attempt,Attempt|Init,Init|Header,Header|Block,Block
| Transactions,Transactions|PayloadTrie,PayloadTrie|SystemCall,SystemCall|Withdrawals,Withdrawals
| Requests,Requests|AccessList,AccessList|AccessCheck,AccessCheck|StateRoot,StateRoot=>true | _,_=>false end.
Lemma same_phase_eq a b:same_phase a b=true ->a=b.
Proof. destruct a,b;(reflexivity || discriminate). Qed.

(** The prices of the calls of execute_block. *)
Definition block_cost (p:prices) (f:mlstring):N:=
if bool_decide(f=loop_name) then p Transactions
else if bool_decide(f=strlit "build_mpt_indexed") then p PayloadTrie
else if bool_decide(f=strlit "process_unchecked_system_transaction") then p SystemCall
else if bool_decide(f=strlit "process_withdrawals") then p Withdrawals
else if bool_decide(f=strlit "process_general_purpose_requests") then p Requests
else if bool_decide(f=strlit "build_block_access_list_rlp") then p AccessList
else if bool_decide(f=strlit "validate_block_access_list_gas_limit") then p AccessCheck
else p StateRoot.

Definition phase_ok (ph:phase) (n:N):Prop:=match ph with
| Oversized=>forall input out,1073741808<guest_input_length input ->input_work_budget input out n
| Main=>all_starts(fun start=>forall hash verify,
reached_budget Qz1d.entry_call start (function_body guestFn_htr_new_payload_request) hash ->
reached_budget Qz1d.entry_call start (function_body guestFn_verify_stateless_new_payload) verify ->
reached_budget Qz1d.entry_call start (function_body guestFn_main) (n+hash+verify))
| Merkle=>all_starts(fun start=>reached_budget Qz1d.entry_call start (function_body guestFn_htr_new_payload_request) n)
| Attempt=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall init header block,
reached_budget Qz1d.entry_call start (function_body guestFn_state_init) init ->
reached_budget Qz1d.entry_call start (function_body guestFn_payload_header) header ->
reached_budget Qz1d.entry_call start (function_body guestFn_execute_block) block ->
reached_budget Qz1d.entry_call start (function_body guestFn_run_attempt) (n+init+header+block))
| Block=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall cost,
block_callees Qz1d.entry_call start cost ->reached_budget Qz1d.entry_call start tx_loop (4+cost loop_name) ->
reached_budget Qz1d.entry_call start block_body (open_value cost (n,block_sites)))
| Init=>covered_budget (function_body guestFn_state_init) n
| Header=>covered_budget (function_body guestFn_payload_header) n
| Transactions=>covered_budget tx_loop (4+n)
| PayloadTrie=>covered_budget (function_body guestFn_build_mpt_indexed) n
| SystemCall=>covered_budget (function_body guestFn_process_unchecked_system_transaction) n
| Withdrawals=>covered_budget (function_body guestFn_process_withdrawals) n
| Requests=>covered_budget (function_body guestFn_process_general_purpose_requests) n
| AccessList=>covered_budget (function_body guestFn_build_block_access_list_rlp) n
| AccessCheck=>covered_budget (function_body guestFn_validate_block_access_list_gas_limit) n
| StateRoot=>covered_budget (function_body guestFn_compute_state_root) n
end.
Definition phases_ok (p:prices):Prop:=forall ph,phase_ok ph (p ph).

Definition replaced (p:prices) (ph:phase) (n:N):prices:=fun x=>if same_phase ph x then n else p x.
Theorem replace_phase p ph n:phases_ok p ->phase_ok ph n ->phases_ok(replaced p ph n).
Proof. intros H Here x;unfold replaced;destruct(same_phase ph x) eqn:E;[apply same_phase_eq in E;subst x;exact Here|exact(H x)]. Qed.

Definition block_total (p:prices):N:=p Block+(2*p SystemCall+p Transactions+p Withdrawals+p Requests+p AccessList+p AccessCheck+p StateRoot+3*p PayloadTrie).
Definition attempt_total (p:prices):N:=p Attempt+p Init+p Header+block_total p.
Definition entry_total (p:prices) (attempt:N):N:=1+(p Main+p Merkle+(attempt+119)).
Definition work_total (p:prices):N:=N.max (p Oversized) (entry_total p (attempt_total p)).

Lemma block_total_value p:open_value (block_cost p) (p Block,block_sites)=block_total p.
Proof.
unfold open_value,block_sites;cbn [fst snd map fold_right].
change (block_cost p (strlit "$transaction_loop")) with (p Transactions).
change (block_cost p (strlit "build_mpt_indexed")) with (p PayloadTrie).
change (block_cost p (strlit "process_unchecked_system_transaction")) with (p SystemCall).
change (block_cost p (strlit "process_withdrawals")) with (p Withdrawals).
change (block_cost p (strlit "process_general_purpose_requests")) with (p Requests).
change (block_cost p (strlit "build_block_access_list_rlp")) with (p AccessList).
change (block_cost p (strlit "validate_block_access_list_gas_limit")) with (p AccessCheck).
change (block_cost p (strlit "compute_state_root")) with (p StateRoot).
unfold block_total;lia.
Qed.

Local Ltac named_callee D name fn args ret Bound:=
let Fn:=fresh in assert(Fn:FLOOKUP guest_table(strlit name)=Some(args,(function_body fn,ret))) by(vm_compute;reflexivity);
rewrite Fn in D;injection D as _ <- _;exact Bound.
Lemma block_costs_ok (start:state 64 HostMemory) p:let root:=Qz1d.entry_call in
reached_budget root start (function_body guestFn_build_mpt_indexed) (p PayloadTrie) ->
reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (p SystemCall) ->
reached_budget root start (function_body guestFn_process_withdrawals) (p Withdrawals) ->
reached_budget root start (function_body guestFn_process_general_purpose_requests) (p Requests) ->
reached_budget root start (function_body guestFn_build_block_access_list_rlp) (p AccessList) ->
reached_budget root start (function_body guestFn_validate_block_access_list_gas_limit) (p AccessCheck) ->
reached_budget root start (function_body guestFn_compute_state_root) (p StateRoot) ->
block_callees root start (block_cost p).
Proof.
cbv zeta;intros T S W R A C O f args q sh Member D.
unfold block_calls in Member;cbn [map List.In] in Member;destruct Member as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- change (block_cost p (strlit "process_unchecked_system_transaction")) with (p SystemCall).
named_callee D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction [(strlit "target",One);(strlit "data",One);(strlit "data_n",One)] One S.
- change (block_cost p (strlit "process_withdrawals")) with (p Withdrawals).
named_callee D "process_withdrawals" guestFn_process_withdrawals [(strlit "pl",One)] One W.
- change (block_cost p (strlit "process_general_purpose_requests")) with (p Requests).
named_callee D "process_general_purpose_requests" guestFn_process_general_purpose_requests (@nil (mlstring*shape)) One R.
- change (block_cost p (strlit "build_block_access_list_rlp")) with (p AccessList).
named_callee D "build_block_access_list_rlp" guestFn_build_block_access_list_rlp (@nil (mlstring*shape)) (Comb [One;One]) A.
- change (block_cost p (strlit "validate_block_access_list_gas_limit")) with (p AccessCheck).
named_callee D "validate_block_access_list_gas_limit" guestFn_validate_block_access_list_gas_limit [(strlit "block_gas_limit",One)] One C.
- change (block_cost p (strlit "compute_state_root")) with (p StateRoot).
named_callee D "compute_state_root" guestFn_compute_state_root [(strlit "out",One)] One O.
- change (block_cost p (strlit "build_mpt_indexed")) with (p PayloadTrie).
named_callee D "build_mpt_indexed" guestFn_build_mpt_indexed [(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)] One T.
Qed.

(** From main to the entry call. *)
Lemma entry_from_main (s:state 64 HostMemory) n:mapped s ->
reached_budget Qz1d.entry_call s (function_body guestFn_main) n ->
Qzd2.work_at s Qz1d.entry_call (1+n).
Proof.
intros M Body r t k.
refine (reached_quote_with_loops Qz1d.entry_call s (fun _ _=>None) (only_call(strlit "main") n) _ Qz1d.entry_call (1+n) Logic.I eq_refl s r t k (reached_root _ _) M).
intros f args q sh price Decl Q;unfold only_call in Q;destruct(bool_decide _) eqn:B;[|discriminate Q].
apply bool_decide_spec in B;subst f;injection Q as <-.
named_callee Decl "main" guestFn_main (@nil (mlstring*shape)) One Body.
Qed.

Theorem phases_cover_work p:phases_ok p ->covered_work (work_total p).
Proof.
intros H input Gas out events E O.
destruct(N.ltb_spec 1073741808 (guest_input_length input)) as[Big|Fits].
{ apply(work_budget_mono input out (p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(work_budget_mono input out (entry_total p (attempt_total p)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped (set_clock k s0)) by (split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Try:reached_budget Qz1d.entry_call (set_clock k s0) (function_body guestFn_run_attempt) (attempt_total p)).
{ destruct(request_admitted input) eqn:Allowed.
2:{ intros u r v w Path;pose proof(installed_attempt_admitted input ctxt s0 k u D Path);congruence. }
unfold request_admitted in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000) by(change(le64 input(payload_start input+412)<=200000000) in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k) by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _ (H Attempt));[exact(Use _ (H Init))|exact(Use _ (H Header))|].
rewrite <-block_total_value;apply(Use _ (H Block)).
- exact(block_costs_ok (set_clock k s0) p (Use _ (H PayloadTrie)) (Use _ (H SystemCall)) (Use _ (H Withdrawals)) (Use _ (H Requests))
(Use _ (H AccessList)) (Use _ (H AccessCheck)) (Use _ (H StateRoot))).
- exact(Use _ (H Transactions)). }
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (wrapper_chain_work _ _ _ Try)) as Whole.
exact(entry_from_main (set_clock k s0) _ Map Whole res t j Run ltac:(intros ->;exact Outcome) Work).
Qed.
End Qz2e1a.

Module Qz2e1b.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import Qzce Qz6e4 Qz6e8 Qz1ab Qz6f6 Qz6e1 Qz240 Qz82b Qz27a Qz860 Qz823 Qz861 Qz701 Qz463 Qz1c8 Qz23f Qz23a Qz23e Qz817 Qz7ad Qz22 Qz1d9 Qz245 Qz278 Qz279 Qz1db Qz1ce Qz6ed.
Open Scope N_scope.
Open Scope hol_string_scope.
(** The numbers behind today's prices, computed apart from the theorems. *)
Definition driver_total row credit:=9+(4+row)*credit.
Definition message_literal:=4407660785509045020107165802110628456767192026243406053079107858195919036520465613251866.
Definition transaction_literal:=13466609398749234132536730127523469323695535954255232195628090647354416082125984331988495535939693837190337.
Lemma message_checked:normal_lookup(message_table_at(driver_total ordered_row word_root_cap))(strlit "process_message_call")=Some message_literal.
Proof. vm_compute;reflexivity. Qed.
Lemma transaction_checked:transaction_cost message_literal incorporation_work=Some transaction_literal.
Proof. vm_compute;reflexivity. Qed.
End Qz2e1b.

Module Qz2e1c.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6ed Qz814.
Import Qz10 Qzc Qz1df Qz5 Qz3 Qz17 Qz7e Qz22 Qz1d9 Qz1db Qz23a Qz23e Qz819 Qz815 Qz7ad Qz1c7 Qz244 Qz27a Qz817 Qz818 Qz6e4 Qz1224 Qz2d3 Qz6e5 Qz16a Qz6e0 Qz860 Qz23f Qz1c8 Qz1c6 Qz2a3.
Import Qz279 Qz6e1 Qz701 Qz6fe Qz1c5 Qz296 Qz6f5 Qz240 Qz230 Qz1ce Qz43a Qz828 Qzce Qz1ab Qz6e8 Qz939 Qz463 Qz861 Qz6f4 Qz2cd Qz27f Qz245 Qz6fc Qz1a2 Qz28a Qz823 Qz82b Qz278 Qz5f Qz6f6.
Import Qz2e18 Qz2e17 Qz2e19 Qz2e1a Qz2e1b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

(** * How the bound of one phase follows from bounds of the functions below it *)
Definition mpt_set_body:=function_body guestFn_mpt_set.
Definition mpt_root_body:=function_body guestFn_mpt_root.
Definition trie_body:=function_body guestFn_build_mpt_indexed.
Definition message_body:=function_body guestFn_process_message_call.
Definition frames_body:=function_body guestFn_run_frames.
Definition decoder_body:=function_body guestFn_decode_witness_to_mpt.
Definition truncate_body:=function_body guestFn_htab_truncate.

Lemma budget_one p n q m:(forall start:state 64 HostMemory,reached_budget Qz1d.entry_call start p n ->reached_budget Qz1d.entry_call start q m) ->
covered_budget p n ->covered_budget q m.
Proof. intros H;apply covered_map;intros input ctxt s0 k;exact(H _). Qed.
Lemma budget_two p n q m r l:(forall start:state 64 HostMemory,reached_budget Qz1d.entry_call start p n ->
reached_budget Qz1d.entry_call start q m ->reached_budget Qz1d.entry_call start r l) ->
covered_budget p n ->covered_budget q m ->covered_budget r l.
Proof. intros H A B;refine(covered_map _ _ _(covered_both _ _ A B));intros input ctxt s0 k [X Y];exact(H _ X Y). Qed.

Theorem trie_from u d:covered_budget mpt_set_body u ->covered_budget mpt_root_body d ->covered_budget trie_body (sized_trie_work u d).
Proof. apply budget_two;intros start U D;exact(sized_indexed_trie_budget _ start _ _ U D). Qed.
Theorem header_from n:covered_budget trie_body n ->phase_ok Header (header_fixed_work+2*n).
Proof. apply budget_one;intros start T;exact(header_budget_from_indexed_trie _ start _ T). Qed.
Theorem transactions_from t:covered_budget tx_body t ->phase_ok Transactions (window_rows t).
Proof. apply budget_one;intros start T;exact(window_transaction_loop _ start _ T). Qed.
Theorem transaction_from m i t:transaction_cost m i=Some t ->covered_budget message_body m ->covered_budget merge_body i ->covered_budget tx_body t.
Proof. intro Q;apply budget_two;intros start M I;exact(transaction_cost_sound _ start m i t Q M I). Qed.
Theorem system_from m i:covered_budget message_body m ->covered_budget merge_body i ->phase_ok SystemCall (raw_work m i).
Proof. apply budget_two;intros start M I;exact(raw_system_work _ start m i M I). Qed.
Theorem requests_from m i:covered_budget message_body m ->covered_budget merge_body i ->phase_ok Requests (general_work m i).
Proof. apply budget_two;intros start M I;exact(general_request_work _ start m i M I). Qed.
Theorem withdrawals_from i:covered_budget merge_body i ->phase_ok Withdrawals (withdrawals_fixed+i).
Proof. apply budget_one;intros start I;exact(withdrawal_work _ start i I). Qed.
Theorem message_from driver m:normal_lookup(message_table_at driver)(strlit "process_message_call")=Some m ->
covered_budget frames_body driver ->covered_budget message_body m.
Proof. intro Q;apply budget_one;intros start R;exact(mapped_message_budget _ start driver m Q R). Qed.
Theorem state_root_from u d w n:full_root_calc u d w=Some n ->covered_budget mpt_set_body u ->covered_budget mpt_root_body d ->
covered_budget (function_body guestFn_mpt_from_witness) w ->phase_ok StateRoot n.
Proof.
intros Q U D W;refine(covered_map _ _ _(covered_both _ _ U(covered_both _ _ D W))).
intros input ctxt s0 k (A & B & C);exact(full_root_budget _ _ u d w n A B C Q).
Qed.

(** * All phases from the bounds of the functions below them: mpt_set u, mpt_root d, build_mpt_indexed as
    computed from these, process_message_call m, incorporate_tx_into_block i, process_transaction t,
    build_block_access_list_rlp a, compute_state_root s. *)
Definition composed (u d m i t a s:N) (ph:phase):N:=match ph with
| Oversized=>oversized_entry_price
| Main=>startup_fine_price+main_tail_fixed
| Merkle=>merkle_segment_price
| Attempt=>capped_fixed_work
| Init=>init_segment_work
| Header=>header_fixed_work+2*sized_trie_work u d
| Block=>block_fixed
| Transactions=>window_rows t
| PayloadTrie=>sized_trie_work u d
| SystemCall=>raw_work m i
| Withdrawals=>withdrawals_fixed+i
| Requests=>general_work m i
| AccessList=>a
| AccessCheck=>access_check_price
| StateRoot=>s end.
Theorem composed_ok u d m i t a s:
covered_budget mpt_set_body u ->covered_budget mpt_root_body d ->covered_budget message_body m ->covered_budget merge_body i ->
covered_budget tx_body t ->phase_ok AccessList a ->phase_ok StateRoot s ->phases_ok(composed u d m i t a s).
Proof.
revert u d m i t a s;intros set_n root_n message_n merge_n tx_n list_n state_n SetWork RootWork MessageWork MergeWork TxWork ListWork StateWork ph;destruct ph;cbn [composed].
- exact oversized_input_work.
- intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(main_reached_work Qz1d.entry_call (set_clock k s0) hash verify (entry_shared_decls guestAst _ s0 D) H V) as W.
unfold main_body_price in W;rewrite <-!N.add_assoc in *;exact W.
- intros input Gas out events E O ctxt s0 k res fin C D Run Outcome;exact(everywhere_reached _ _ _ _ merkle_segments_work).
- refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(capped_reached_attempt _ _ a b c A B C).
- refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k D;apply reached_state_init_price;intros st Path _;exact(installed_initializer_arenas input ctxt s0 k D st Path).
- exact(header_from _ (trie_from _ _ SetWork RootWork)).
- refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k _;cbv zeta;intros cost Calls Loop;exact(reached_block_work _ _ cost Calls Loop).
- exact(transactions_from _ TxWork).
- exact(trie_from _ _ SetWork RootWork).
- exact(system_from _ _ MessageWork MergeWork).
- exact(withdrawals_from _ MergeWork).
- exact(requests_from _ _ MessageWork MergeWork).
- exact ListWork.
- refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k _;exact(everywhere_reached _ _ _ _ (@block_access_gas_work HostMemory)).
- exact StateWork.
Qed.


(** * The bounds of today, from the facts of IRBackStartsFacts *)
Section Today.
Hypothesis covered_facts:covered_starts start_facts.
(** The frame loop: a potential that falls in every round, and the price of a round. *)
Theorem driver_from row credit:
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall h,reached Qz1d.entry_call start frames_body h ->mapped h ->exists n,gas_potential h n /\n<=credit) ->
covered_budget frame_iteration row ->covered_budget frames_body (driver_total row credit).
Proof.
intros Fund Row;refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ Fund Row))).
intros input ctxt s0 k (Facts & F & R);unfold start_facts in Facts;cbv zeta in Facts.
destruct Facts as(_ & _ & _ & _ & Pay & _).
exact(priced_spill_run_frames_from_transitions _ _ row credit Pay F R).
Qed.

Theorem set_today:covered_budget mpt_set_body running_set_price.
Proof. refine(covered_map _ _ _ covered_facts);intros input ctxt s0 k (_ & _ & _ & _ & _ & _ & U & _);exact U. Qed.
Theorem root_today:covered_budget mpt_root_body unit_root_price.
Proof. refine(covered_map _ _ _ covered_facts);intros input ctxt s0 k (_ & _ & _ & _ & _ & _ & _ & R & _);exact R. Qed.
Theorem row_today:covered_budget frame_iteration ordered_row.
Proof.
refine(covered_map _ _ _ covered_facts);intros input ctxt s0 k (_ & _ & _ & _ & _ & _ & _ & _ & T & W).
exact(mapped_ordered_iteration_budget _ _ T W).
Qed.
Theorem decoder_today:covered_budget decoder_body public_decoder_work.
Proof.
refine(covered_map _ _ _ covered_facts);intros input ctxt s0 k (_ & _ & _ & _ & _ & _ & _ & _ & _ & W).
intros s r fin j Site M;exact(ordered_public_decoder s M (W s Site M) r fin j).
Qed.
Theorem from_witness_today:covered_budget (function_body guestFn_mpt_from_witness) from_witness_work.
Proof. refine(covered_map _ _ _ covered_facts);intros input ctxt s0 k (_ & _ & _ & _ & _ & _ & _ & _ & _ & W);exact(reached_witness_root _ _ W). Qed.
Theorem merge_today:covered_budget merge_body incorporation_work.
Proof. refine(budget_one _ _ _ _ _ decoder_today);intros start D;exact(witness_incorporation _ start D). Qed.
Theorem driver_today:covered_budget frames_body (driver_total ordered_row word_root_cap).
Proof.
apply driver_from;[|exact row_today].
refine(covered_map _ _ _ covered_facts);intros input ctxt s0 k (_ & _ & _ & _ & _ & F & _);exact F.
Qed.
Theorem message_today:covered_budget message_body message_literal.
Proof. exact(message_from _ _ message_checked driver_today). Qed.
Theorem transaction_today:covered_budget tx_body transaction_literal.
Proof. exact(transaction_from _ _ _ transaction_checked message_today merge_today). Qed.

Local Opaque full_root_calc running_set_price unit_root_price from_witness_work running_state_root.
Theorem state_root_today:phase_ok StateRoot running_state_root.
Proof.
assert(Q:full_root_calc running_set_price unit_root_price from_witness_work=Some running_state_root).
{ pose proof running_state_root_checked as Q;unfold running_state_root_quote in Q;exact Q. }
exact(state_root_from running_set_price unit_root_price from_witness_work running_state_root Q set_today root_today from_witness_today).
Qed.
Theorem access_list_today:phase_ok AccessList counted_access_price.
Proof.
refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k _.
exact(access_encoding_price _ _ whole_sort_price counted_access_price (everywhere_reached _ _ sort_fn whole_sort_price (@whole_sort_sound HostMemory)) counted_access_checked).
Qed.
Definition today:prices:=composed running_set_price unit_root_price message_literal incorporation_work transaction_literal counted_access_price running_state_root.
Theorem today_ok:phases_ok today.
Proof. exact(composed_ok _ _ _ _ _ _ _ set_today root_today message_today merge_today transaction_today access_list_today state_root_today). Qed.
End Today.
End Qz2e1c.

Module Qz2e1d.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Qz20e Qz211 Qz210 Qz20f Qz213 Qz215 Qz20d.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

(* A Word Tick already pays for the Stack Tick. A raise-stub call is
   charged to an escaping exception, never to a fall-through branch. *)
Section Cost.
Context {a:N} {c F:Type}.
Implicit Types (p q:wordLang.prog a) (s:wordSem.state a (N*c) F).
Definition escape (r:option (wordSem.result a)) : N :=
match r with Some (wordSem.Exception _ _) => 1 | _ => 0 end.
Definition half_budget R b p s := budget R b p s / 2.
Definition charged R b p s :=
half_budget R b p s + escape (fst (wordSem.evaluate (p,s))).
Lemma tick_free ac s : bounded_goal 0 ac (wordLang.Tick,s).
Proof.
goal_intro. wev Hev. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
pose proof H as HS0. sr_destr HS0.
exists 0. rewrite set_clock_add0, ev_tick, <- Hclock.
destruct (wordSem.clock s =? 0) eqn:Ec; injection Hev as <- <-.
- eexists; eexists; split; [lia|]. split; [reflexivity|]. cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi2|exact Hclock].
- eexists; eexists; split; [lia|]. split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
apply state_rel_dec_clock, H.
Qed.
Lemma raised ac n s R : bounded_goal (charged R 0 (wordLang.Raise n) s) ac (wordLang.Raise n,s).
Proof.
destruct (wordSem.evaluate (wordLang.Raise n,s)) as [z u] eqn:E.
destruct (decide (z=Some wordSem.Error)) as [err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls [run [good _]]. congruence. }
eapply widen with (b:=1); [|apply primitive_simulation; reflexivity].
unfold charged. rewrite E. wev E.
destruct (wordSem.get_var n s); [|injection E as <- _; contradiction].
destruct (wordSem.jump_exc s) as [[v [x y]]|]; injection E as <- _; [cbn [fst escape]; lia|contradiction].
Qed.
Lemma charged_sequence R b d ac p q s :
bounded_goal (charged R b p s) ac (p,s) ->
(forall u, wordSem.evaluate (p,s)=(None,u) -> bounded_goal (charged R d q u) ac (q,u)) ->
bounded_goal (charged R (b+d) (wordLang.Seq p q) s) ac (wordLang.Seq p q,s).
Proof.
intros first next. eapply widen; [|exact (sequence_simulation ac p q s _ (charged R d q) first next)].
unfold sequence_grade,charged,half_budget,budget. rewrite wev_seq. destruct (wordSem.evaluate (p,s)) as [r u] eqn:E.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as le1.
destruct r as [r|]; cbn [fst snd escape].
- rewrite bool_decide_eq_false_2 by discriminate; cbn [fst snd escape]; lia.
- rewrite bool_decide_eq_true_2 by reflexivity.
destruct (wordSem.evaluate (q,u)) as [z v] eqn:D. cbn [fst snd escape].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ D)) as le2.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma charged_branch R b d ac cmp r ri p q s :
bounded_goal (charged R b p s) ac (p,s) -> bounded_goal (charged R d q s) ac (q,s) ->
bounded_goal (charged R (N.max b d) (wordLang.If cmp r ri p q) s) ac (wordLang.If cmp r ri p q,s).
Proof.
intros P Q. eapply widen; [|exact (branch_simulation ac cmp r ri p q s _ _ P Q)].
unfold branch_grade,charged,half_budget,budget. rewrite (wordSem.evaluate_eqn (wordLang.If cmp r ri p q) s).
cbn [wordSem.evaluate_body]. destruct (wordSem.get_var r s) as [x|]; [|apply N.le_0_l].
destruct (wordSem.get_var_imm ri s) as [y|]; [|apply N.le_0_l].
destruct (wordSem.word_cmp cmp x y) as [[|]|]; [lia|lia|apply N.le_0_l].
Qed.
Lemma charged_loop R b ac names p en s : b<=R ->
(forall x, wordSem.cut_state (names,LN) s=Some x -> bounded_goal (charged R b p x) ac (p,x)) ->
(forall x r u, wordSem.cut_state (names,LN) s=Some x -> wordSem.evaluate (p,x)=(r,u) ->
wordSem.cont_loop r=true -> wordSem.clock u<>0 -> bounded_goal (charged R b (wordLang.Loop names p en) (wordSem.dec_clock u))
ac (wordLang.Loop names p en,wordSem.dec_clock u)) ->
bounded_goal (charged R b (wordLang.Loop names p en) s) ac (wordLang.Loop names p en,s).
Proof.
intros cap body again.
eapply widen; [|exact (loop_step ac names p en s (charged R b p) (charged R b (wordLang.Loop names p en)) body again)].
unfold loop_step_grade,charged,half_budget,budget. rewrite (wev_loop names p en s).
destruct (wordSem.cut_state (names,LN) s) as [x|] eqn:X; [|apply N.le_0_l].
pose proof (proj1 (wcut_state_fields _ _ _ X)) as Xc. rewrite Xc.
destruct (wordSem.evaluate (p,x)) as [r u] eqn:U. cbn [fst snd escape].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ U)) as Uc. rewrite Xc in Uc.
destruct (wordSem.cont_loop r) eqn:Loop.
- assert (A : escape r=0) by (destruct r as [[| | | | | | |]|]; try discriminate; reflexivity). rewrite A. destruct (wordSem.clock u=?0) eqn:H.
+ unfold wordSem.flush_state; cbn [fst snd escape]; ws_fields; lia.
+ apply N.eqb_neq in H.
destruct (wordSem.evaluate (wordLang.Loop names p en,wordSem.dec_clock u)) as [z v] eqn:V. cbn [fst snd escape].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ V)) as Vc.
unfold wordSem.dec_clock in Vc |- *; ws_fields.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+1+((wordSem.clock u-1)-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
- rewrite N.add_0_r. destruct (bool_decide (r=Some (wordSem.Break 0))) eqn:Br; [apply bool_decide_spec in Br; subst r|destruct r as [[| | | | | | |]|]; reflexivity].
destruct (wordSem.cut_state (en,LN) u) as [v|] eqn:V; [|reflexivity].
cbn [fst snd escape]. rewrite (proj1 (wcut_state_fields _ _ _ V)); reflexivity.
Qed.
End Cost.
End Qz2e1d.

Module Qz2e1e.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Qz20e Qz211 Qz210 Qz20f Qz213 Qz215 Qz20d.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qz2e1d.
Import code.
(* Static price counts shared operations. The escaping exception has
   its own unit of credit reserved at each call boundary. *)
Section Segments.
Context {a:N}.
(* Prices here are in half ticks. Only the final bound on each subrun rounds down.
   Indirect calls reserve the largest entry premium. These labels are hints,
   validated by the table check and not assumed by the simulation. *)
Definition premium (dest:option N) := match dest with
| Some n=>if n=?66 then 5 else if (n=?90) then 3 else
  if (n=?68)||(n=?71)||(n=?74)||(n=?94)||(n=?246)||(n=?248) then 1 else 0
| None =>5 end.
Definition is_tick (p:wordLang.prog a) := match p with wordLang.Tick=>true|_=>false end.
Fixpoint segment_price (p : wordLang.prog a) :=
match p with
| wordLang.Seq l r =>combine (fun b d=>if is_tick l then b+d-3 else b+d) (segment_price l) (segment_price r)
| wordLang.If _ _ _ l r=>combine N.max (segment_price l) (segment_price r)
| wordLang.Loop _ body _=>match segment_price body with Some b=>if b<=?3 then Some b else None|None=>None end
| wordLang.Call None d _ None=>Some (premium d)
| wordLang.Call None _ _ (Some _)=>None
| wordLang.Call (Some (_,(_, (ret,_)))) d _ h=>combine (fun x y=>premium d + N.max x y) (segment_price ret)
(match h with Some (_, (q,_))=>segment_price q|None=>Some 0 end)
| wordLang.Tick | wordLang.Raise _ => Some 0
| wordLang.ShareInst _ _ _=>Some 2
| _=>primitive_price p end.
Definition program_rate (ds : list (N*(N*wordLang.prog a))) :=
List.fold_right (fun f acc=>combine (fun b=>N.max (b-premium (Some (fst f)))) (segment_price (snd(snd f))) acc) (Some 1) ds.
Definition priced_code (code0 : num_map (N*wordLang.prog a)) rate := forall idx ns p, lookup idx code0=Some(ns,p) ->
exists b, segment_price p=Some b /\ b<=rate+premium (Some idx).
Lemma program_rate_sound ds rate : program_rate ds=Some rate -> priced_code (fromAList ds) rate.
Proof.
intros computed idx ns p L. rewrite lookup_fromAList in L; apply ALOOKUP_In in L.
induction ds as [|[i [m q]] ds IH] in rate,computed,L|-*; [contradiction|].
change (combine (fun b=>N.max (b-premium (Some i))) (segment_price q) (program_rate ds)=Some rate) in computed.
destruct (segment_price q) as [x|] eqn:X,(program_rate ds) as [y|] eqn:Y; try discriminate computed.
injection computed as <-. destruct L as [E|L].
- injection E as <- _ <-; eexists; split; [exact X|]. unfold premium; lia.
- destruct (IH _ eq_refl L) as [b [B le]]; exists b; split; [exact B|lia].
Qed.
Lemma priced_no_install p : forall b, segment_price p=Some b -> wordConvs.no_install p.
Proof.
revert p; fix IH 1; intros p b B; destruct p; cbn [segment_price primitive_price] in B;
unfold wordConvs.no_install; cbn [wordConvs.not_created_subprogs]; try discriminate B; try exact Logic.I; try discriminate.
- destruct o as [[vs [live [ret labels]]]|],o1 as [[v [handler [l1 l2]]]|]; cbn [combine] in B; try discriminate.
all: try unfold combine in B; repeat match type of B with context [match segment_price ?q with _=>_ end]=>destruct (segment_price q) eqn:? end; try discriminate.
all: repeat split; try discriminate; first [eapply IH; eassumption|exact Logic.I].
- unfold combine in B; destruct (segment_price p1) eqn:X,(segment_price p2) eqn:Y; try discriminate.
split; [eapply IH; exact X|eapply IH; exact Y].
- unfold combine in B; destruct (segment_price p1) eqn:X,(segment_price p2) eqn:Y; try discriminate.
split; [eapply IH; exact X|eapply IH; exact Y].
- destruct (segment_price p) eqn:X; try discriminate. eapply IH; exact X.
Qed.
End Segments.
Section Soundness.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F).
Lemma continuation_price ret dest args h b r u q y :
segment_price (wordLang.Call ret dest args h)=Some b -> call_follow ret h r u=Some(q,y) ->
exists d, segment_price q=Some d /\ premium dest+d<=b.
Proof.
destruct ret as [[vs [live [p labels]]]|]; [|destruct h; simpl; discriminate].
destruct h as [[v [handler labels']]|]; cbn [segment_price call_follow]; unfold combine;
destruct (segment_price p) eqn:P; try discriminate.
all: repeat match goal with |- context[match segment_price ?t with _=>_ end] => destruct (segment_price t) eqn:? end; try discriminate.
all: intros E; injection E as <-; destruct r as [[| | | | | | |]|]; try discriminate;
repeat match goal with |- context[match wordSem.pop_env ?st with _=>_ end]=>destruct (wordSem.pop_env st) end; try discriminate;
intros E; injection E as <- <-; eexists; split; first [eassumption|lia].
Qed.
Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state; destruct (wordSem.cut_env _ _); [|discriminate]; intros E; injection E as <-; reflexivity. Qed.
Lemma priced_code_preserved R b (p:wordLang.prog a) s r u : priced_code (wordSem.code s) R ->
segment_price p=Some b -> wordSem.evaluate (p,s)=(r,u) -> wordSem.code u=wordSem.code s.
Proof.
intros table price run. symmetry. eapply no_install_evaluate_const_code; split; [exact run|].
split; [eapply priced_no_install; exact price|]. intros i n q found.
destruct (table i n q found) as [d [D _]]; eapply priced_no_install; exact D.
Qed.

Lemma child_credit ret dest args h s p x :
call_child ret dest args h s=Some(p,x) ->
exists idx n, lookup idx (wordSem.code s)=Some(n,p) /\ premium (Some idx)<=premium dest.
Proof.
intros C. destruct (child_fields _ _ _ _ _ _ _ C) as (_ & _ & i & n & L).
destruct dest as [d|].
- unfold call_child in C. destruct (wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct (lookup d (wordSem.code s)) as [[m q]|] eqn:E; [|discriminate].
destruct (LENGTH _ =? m); [|discriminate].
destruct ret as [[vs [live rest]]|]; cbn in C.
+ destruct (wordSem.cut_envs _ _); [|discriminate]. injection C as <- _. exists d,m; split; [exact E|lia].
+ injection C as <- _. exists d,m; split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. repeat match goal with |-context[if ?e then _ else _]=>destruct e end;lia.
Qed.

Lemma call_credit ret dest args h b :
segment_price (wordLang.Call ret dest args h : wordLang.prog a)=Some b ->
premium dest<=b.
Proof.
destruct ret as [[vs [live [p labels]]]|],h as [[v [handler labs]]|]; cbn [segment_price combine]; try unfold combine;
repeat match goal with |- context[match segment_price ?p with _=>_ end]=>destruct (segment_price p) end;
try discriminate; intros E; injection E as <-; lia.
Qed.

Lemma split_budget ac R b ret dest args h s :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal (half_budget R (R+premium dest) p x) ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal (half_budget R b q y) ac (q,y)) ->
bounded_goal (half_budget R (premium dest + b) (wordLang.Call ret dest args h) s) ac (wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct (wordSem.clock s=?0) eqn:zero.
{ apply N.eqb_eq in zero. eapply widen; [apply (N.le_0_l)|].
change (bounded_goal (0+0) ac (wordLang.Call ret dest args h,s)).
apply call_components; intros; contradiction. }
apply N.eqb_neq in zero. destruct (call_child ret dest args h s) as [[p x]|] eqn:C.
2:{ eapply widen; [apply N.le_0_l|]. change (bounded_goal (0+0) ac (wordLang.Call ret dest args h,s)).
apply call_components; intros; congruence. }
destruct (wordSem.evaluate(p,x)) as [r u] eqn:E.
destruct (wordSem.evaluate(wordLang.Call ret dest args h,s)) as [z v] eqn:D.
destruct (decide (z=Some wordSem.Error)) as [err|ok].
{ intros k f fs r' u' t bs n bs' n' sp ls [run [good _]]. congruence. }
pose proof (call_path _ _ _ _ _ _ _ _ _ _ _ C zero E D ok) as path.
pose proof (proj1 (proj2 (child_fields _ _ _ _ _ _ _ C))) as Xc.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (B : forall q y, call_child ret dest args h s=Some(q,y) -> wordSem.clock s<>0 -> bounded_goal (half_budget R (R+premium dest) p x) ac (q,y)).
{ intros q y found nz. rewrite C in found; injection found as <- <-. exact (body p x eq_refl nz). }
destruct (call_follow ret h r u) as [[q y]|] eqn:K.
- pose proof (proj2 (follow_fields _ _ _ _ _ _ K)) as Yc.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ path)) as Vc.
eapply widen with (b:=half_budget R (R+premium dest) p x + half_budget R b q y).
+ unfold half_budget,budget. rewrite E,D,path; cbn [snd]. rewrite Xc,Yc.
replace (wordSem.clock s-wordSem.clock v) with (1+((wordSem.clock s-1)-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-.
rewrite K in next; injection next as <- <-. exact (cont _ _ _ _ _ _ eq_refl nz E K).
- subst v. eapply widen with (b:=half_budget R (R+premium dest) p x + 0).
+ unfold half_budget,budget. rewrite E,D; cbn [snd]. rewrite Xc.
replace (wordSem.clock s-wordSem.clock u) with (1+((wordSem.clock s-1)-wordSem.clock u)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-. congruence.
Qed.
Lemma charged_call ac R b ret dest args h s :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal (half_budget R (R+premium dest) p x) ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal (charged R b q y) ac (q,y)) ->
bounded_goal (charged R (premium dest + b) (wordLang.Call ret dest args h) s) ac (wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct (wordSem.evaluate(wordLang.Call ret dest args h,s)) as [z v] eqn:D.
destruct (decide (z=Some wordSem.Error)) as [err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls [run [good _]]. congruence. }
eapply widen with (b:=half_budget R (premium dest + (b+2*escape z)) (wordLang.Call ret dest args h) s).
- unfold charged,half_budget,budget. rewrite D; cbn [fst]; lia.
- apply split_budget; [exact body|]. intros p x r u q y C nz E K.
pose proof (call_path _ _ _ _ _ _ _ _ _ _ _ C nz E D ok) as path. rewrite K in path.
eapply widen; [|exact (cont p x r u q y C nz E K)].
unfold charged,half_budget,budget. rewrite path; cbn [fst]; lia.
Qed.
Lemma reserve R b cap ac p s : b+2<=cap ->
bounded_goal (charged R b p s) ac (p,s) -> bounded_goal (half_budget R cap p s) ac (p,s).
Proof.
intros lt. apply widen. unfold charged,half_budget,budget.
destruct (fst (wordSem.evaluate (p,s))) as [[| | | | | | |]|]; cbn [escape]; lia.
Qed.
(* Only a successful Tick can reach the suffix. Its consumed unit
   pays for three half ticks of suffix cost, even if the suffix raises. *)
Lemma tick_suffix R d ac q s : 3<=R ->
(forall u,wordSem.evaluate(wordLang.Tick,s)=(None,u) -> bounded_goal (charged R d q u) ac (q,u)) ->
bounded_goal (charged R (d-3) (wordLang.Seq wordLang.Tick q) s) ac (wordLang.Seq wordLang.Tick q,s).
Proof.
intros pos next. eapply widen; [|exact (sequence_simulation ac wordLang.Tick q s _ (charged R d q) (tick_free ac s) next)].
unfold sequence_grade,charged,half_budget,budget. rewrite wev_seq.
rewrite (wordSem.evaluate_eqn wordLang.Tick); cbn [wordSem.evaluate_body].
destruct (wordSem.clock s=?0) eqn:T.
- apply N.le_0_l.
- apply N.eqb_neq in T. rewrite bool_decide_eq_true_2 by reflexivity.
destruct (wordSem.evaluate (q,wordSem.dec_clock s)) as [z v] eqn:E.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as C.
change (wordSem.clock v<=wordSem.clock s-1) in C.
cbn [fst snd]. change (wordSem.clock (wordSem.dec_clock s)) with (wordSem.clock s-1).
replace (wordSem.clock s-wordSem.clock v) with (1+(wordSem.clock s-1-wordSem.clock v)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r. lia.
Qed.
Lemma priced_positive ds n : @program_rate a ds=Some n -> 1<=n.
Proof.
induction ds as [|[i [m p]] ds IH] in n|-*.
- cbn;intros [= <-];lia.
- cbn [program_rate List.fold_right snd fst];fold (program_rate ds). unfold combine.
destruct (segment_price p), (program_rate ds);try discriminate. intros [= <-]. specialize (IH _ eq_refl);lia.
Qed.
Theorem segment_simulation ac rate cap (positive:3<=rate) : forall p s b,
wordSem.clock s<=cap -> priced_code (wordSem.code s) (rate-2) ->
segment_price p=Some b -> bounded_goal (charged rate b p s) ac (p,s).
Proof.
induction cap as [cap lower] using (well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind; intros st0 base S table price;
try solve [discriminate price|eapply widen with (b:=0); [apply N.le_0_l|apply primitive_simulation; reflexivity]
| injection price as <-; eapply widen with (b:=1); [unfold charged,half_budget,budget;lia|apply primitive_simulation; reflexivity]
| injection price as <-; apply raised
| eapply widen; [apply N.le_0_l|apply tick_free]].
- pose proof (call_credit _ _ _ _ _ price) as cover.
match type of cover with premium ?dest <= _ =>
replace base with (premium dest + (base-premium dest)) by lia end.
apply charged_call.
+ intros q x C nz. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (child_credit _ _ _ _ _ _ _ C) as (j & m & L & P).
destruct (table _ _ _ L) as (d & D & le).

eapply reserve with (b:=d).
* lia.
* eapply (lower (wordSem.clock x)); [lia|apply N.le_refl|now rewrite code|exact D].
+ intros p x r u q y C nz E K. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (table _ _ _ found) as (d & D & le). destruct (continuation_price _ _ _ _ _ _ _ _ _ price K) as (e & Q & bound).
destruct (follow_fields _ _ _ _ _ _ K) as [Yc Yk]. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) (rate-2)) by now rewrite code.
pose proof (priced_code_preserved _ _ _ _ _ _ T D E) as Ucode.
eapply widen with (b:=charged rate e q y); [unfold charged,half_budget,budget; lia|].
eapply (lower (wordSem.clock y)); [lia|apply N.le_refl|now rewrite Yc,Ucode|exact Q].
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. destruct (is_tick p1) eqn:T.
{ assert (Eq:p1=wordLang.Tick) by (destruct p1;try discriminate;reflexivity).
subst p1. injection B as <-. apply tick_suffix;[exact positive|].
intros u E. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;[lia|now rewrite (priced_code_preserved _ 0 wordLang.Tick _ _ _ table eq_refl E)|reflexivity]. }
apply charged_sequence.
+ apply IHp1; try assumption; auto; lia.
+ intros u E. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)). apply IHp2; try exact eq_refl; try lia.
now rewrite (priced_code_preserved _ _ _ _ _ _ table B E).
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. apply charged_branch; [apply IHp1|apply IHp2]; try assumption; try reflexivity; lia.
- assert (L:segment_price p=Some base /\ base<=3).
{ cbn [segment_price] in price. destruct (segment_price p);try discriminate.
destruct (_<=?_) eqn:Z;try discriminate. injection price as <-;split;[reflexivity|now apply N.leb_le]. }
destruct L as [P L]. apply charged_loop; [lia| |].
+ intros x C. apply IHp; [rewrite (proj1 (wcut_state_fields _ _ _ C)); exact S|now rewrite (cut_code _ _ _ C)|exact P].
+ intros x r u C E again nz. pose proof (proj1 (wcut_state_fields _ _ _ C)) as clk.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) (rate-2)) by now rewrite (cut_code _ _ _ C).
pose proof (priced_code_preserved _ base p _ _ _ T P E) as Ucode.
apply (lower (wordSem.clock (wordSem.dec_clock u))); [unfold wordSem.dec_clock; ws_fields; lia|apply N.le_refl|change (priced_code (wordSem.code u) (rate-2)); now rewrite Ucode|exact price].
Qed.

Corollary entry_simulation ac ds rate dest args s :
program_rate ds=Some rate -> premium dest=0 -> wordSem.code s=fromAList ds ->
bounded_goal ((rate+2)*wordSem.clock s/2) ac (wordLang.Call None dest args None,s).
Proof.
intros score zero table. pose proof (priced_positive _ _ score). eapply widen with (b:=half_budget (rate+2) 0 (wordLang.Call None dest args None) s).
- unfold half_budget,budget; rewrite N.add_0_l; apply N.div_le_mono;[lia|apply N.mul_le_mono_l;lia].
- rewrite <- (N.add_0_r 0),<-zero at 1. apply split_budget.
+ intros q x C nz. destruct (child_fields _ _ _ _ _ _ _ C) as (code0 & clk & idx & n & found).
destruct (child_credit _ _ _ _ _ _ _ C) as (j & m & L & P). rewrite table in L. destruct (program_rate_sound ds rate score _ _ _ L) as (d & D & le).
apply (reserve _ d); [lia|].
apply (segment_simulation ac (rate+2) (wordSem.clock x) ltac:(lia)); [lia| |exact D].
rewrite code0,table,N.add_sub. exact (program_rate_sound ds rate score).
+ intros p x r u q y C nz E K. discriminate K.
Qed.
End Soundness.

Example optimized_rate : program_rate WordPipeline.optimized = Some 1.
Proof. vm_compute. reflexivity. Qed.
End Qz2e1e.

Module Qz2e1f.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import Qz2e1e.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry : forall ds rate ac start (s : wordSem.state a (N * c) ffi_t) k res s1 (t : stackSem.state a c ffi_t) lens,
program_rate ds=Some rate -> premium (Some start)=0 -> wordSem.code s=fromAList ds ->
wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=(rate+2)*wordSem.clock s/2 /\
evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
(n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME (Halt (Word (n2w 2))) /\
isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ds rate ac start s k res s1 t lens price zero code (Hev & Hres & H).
pose proof H as HS. sr_destr HS.
destruct (entry_simulation ac ds rate (SOME start) [0] s price zero code k 0 0 res s1 t Nil (LENGTH (bitmaps t)) Nil
(LENGTH (bitmaps t)) (Seq Skip (Call NONE (inl start) NONE)) lens) as (ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn; reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; reflexivity|].
split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck, t1, res1. split; [exact bound|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct (decide (OPTION_MAP compile_result res = res1)) as [E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by (intros C; exact (C E)).
destruct res as [[x ys|x y|bn|cn| | |fe|]|];
first [ exact HR
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ (proj1 HR))
| destruct HR as (l0 & l & HR0 & _); exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qz2e1f.

Module Qz2e20.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1fa.

Import Qz1fb.
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Import Qz20a Qz20b.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz20c Qz212 Qz217.



Import Qz218 Qz219.

Import stackSem.
Import Qz21a Qz21c Qz21b ExactAllocation.

Import Qz21e Qz1f1 Qz21f AllocationInit Qz221.



Import Qz222 Qz22c.


Import Qz1de.
Import Qz22d.
(** The source clock witnesses termination. The separately bounded Crep
    execution grade pays for the extra Loop instructions on this run. *)














(* This predicate starts after all Word optimizations and register
   allocation. No frontend simulation or Pancake step bound is assumed. *)
Definition optimized_budget {c} (allocated:wordSem.state 64 c HostMemory) out events n :=
exists k r u, k<=n /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,
wordSem.set_clock k allocated)=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).

Theorem stack_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=5*n/2 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as (k & r & u & bound & run & answer & obs).
change (wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k allocated)=(r,u)) in run.
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (safe _ _ _ run) as (mx & depth & fits).
destruct (Qz2e1f.priced_entry WordPipeline.optimized 1 ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
Qz2e1e.optimized_rate eq_refl eq_refl (conj run (conj ok (comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as (extra & v & z & cost & exec & nz1 & nz2 & post).
change (extra<=3*k/2) in cost. change (stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock (k+extra) t)=(z,v)) in exec.
destruct (decide (OPTION_MAP gc.compile_result r=z)) as [<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists (k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as (_ & _ & over). rewrite depth in over; cbn in over; lia.
Qed.

Theorem raw_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=5*n /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stackSem.set_code (fromAList RawCalls.rawCalls) t))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT rel safe cost.
destruct (stack_run_word ac regs lens w t out events n rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (guest_raw_entry t k _ u codeT run ok) as (fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
let raw:=stackSem.set_code (fromAList RawCalls.rawCalls) t in
stack_allocProof.CI rest conf raw -> (forall i, fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=5*n /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stack_allocProof.tr rest gcfn conf (stackSem.regs raw) raw))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct (raw_run_word ac regs lens w t out events n codeT rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (allocation_entry rest gcfn conf raw first_name k _ u invariant (allocation_guest_table raw eq_refl oracle) run ok) as (v & exec & trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64 (N*c) HostMemory) (s:stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
let oracle := (I ## (MAP (@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed := stack_namesProof.make_init guest_names (fromAList StackRemoval.removed) rename_oracle s in
let before := stack_removeProof.make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList StackAllocation.allocated) removed in
let t:=guest_raw_input co before in
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList StackNames.renamed -> compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=5*n+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set (raw:=stack_allocProof.make_init guest_data_conf (fromAList RawCalls.rawCalls) co before).
assert (CI:stack_allocProof.CI (stackSem.compile before) guest_data_conf raw).
{ apply allocation_invariant;[apply allocation_entries_sound,guest_allocation_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply initialized_bitmap_bound;[exact D|exact P]]. }
assert (restore:stack_allocProof.tr (stackSem.compile before) (gc_fun before) guest_data_conf (regs raw) raw=before).
{ apply allocation_reconstruct; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold guest_data_conf;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert (raw_eq:set_code (fromAList RawCalls.rawCalls) t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct (allocated_stack_run_word guest_data_conf (stackSem.compile before) (gc_fun before) ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI) empty related safe cost)
as (k & wr & u & bound & exec & ans & obs).
rewrite raw_eq,restore in exec.
assert (ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ ans). }
assert (empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change (FST(SND((I ## (MAP (@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct (co i) as [cf [ds bits]] eqn:E; specialize (empty i); rewrite E in empty; cbn in empty;subst ds;reflexivity. }
destruct (renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as (v & run & trace).
exists (k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End Qz2e20.

Module Qz2e21.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1fa.

Import Qz1fb.
Import Qz1fc Qz1fd Qz1fe Qz1ff Qz200 Qz201.
Local Open Scope fmap_scope.
Import Qz202.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Definition tariff (x:funname):N:=
 if bool_decide(x=strlit "main") then 4 else
 if bool_decide(x=strlit "op_dispatch") then 43 else
 if bool_decide(x=strlit "run_precompile") then 36 else
 if bool_decide(x=strlit "memeq") then 28 else
 if bool_decide(x=strlit "frame_exception") then 1 else
 if bool_decide(x=strlit "op_push") then 1 else
 if bool_decide(x=strlit "op_jumpdest") then 1 else
 if bool_decide(x=strlit "op_mcopy") then 1 else
 if bool_decide(x=strlit "memcpy") then 14 else
 if bool_decide(x=strlit "memzero") then 14 else
 12.
Section Transfer.
Context {a:N}.
Variable cost:funname->N.
Variable rate:N.
Fixpoint carry (p:crepLang.prog a) (tail:N) :N:=
 match p with
 | crepLang.Dec _ e q=>comparison_cost e + carry q tail
 | crepLang.Seq q r=>carry q (carry r tail)
 | crepLang.If e q r=>comparison_cost e+N.max(carry q tail)(carry r tail)+1
 | crepLang.While e q=>comparison_cost e+2+N.max 24 tail
 | crepLang.Call k f es=>comparisons es+
   (match k with None=>0 |Some(_,None)=>1|Some(_,Some _)=>3 end)+
   (cost f+N.max (N.max 24 tail) (match k with Some(_,Some(_,h))=>24+carry h tail|_=>0 end)-rate)
 | crepLang.Return es=>comparisons es+24
 | crepLang.Skip=>tail
 | crepLang.StoreGlob _ e|crepLang.Assign _ e=>comparison_cost e+tail
 | crepLang.Raise _=>0
 | _=>(match crep_block_ticks p with Some x=>x|None=>0 end)+N.max 24 tail end.
Fixpoint loop_fee (p:crepLang.prog a):N:=match p with
 | crepLang.Dec _ _ q=>loop_fee q
 | crepLang.Seq q r|crepLang.If _ q r=>N.max(loop_fee q)(loop_fee r)
 | crepLang.While e q=>N.max(comparison_cost e+carry q 24-24)(loop_fee q)
 | crepLang.Call (Some(_,Some(_,h))) _ _=>loop_fee h
 | _=>0 end.
End Transfer.
Section Segments.
Context {a:N}.
Definition follows (r:option (crepSem.result a)) k:N:=match r with None=>k|Some (crepSem.Exception _)=>0|Some _=>24 end.
Lemma follows_le r k:follows r k<=N.max k 24.
Proof. destruct r as [[]|];cbn [follows];lia. Qed.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
carry tariff 28 p 24<=24+tariff name /\ loop_fee tariff 28 p<=28.
Definition segment_bound (g : @grader a F) cap := forall p s r u next,
crepSem.code s=code0 -> loop_fee tariff 28 p<=28 -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
g p s + follows r next <= carry tariff 28 p next + 28*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u next :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> loop_fee tariff 28 (crepLang.Call k name es)<=28 ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
grade_layer lower (crepLang.Call k name es) s+follows r next <= carry tariff 28 (crepLang.Call k name es) next+28*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok enough. pose proof(follows_le r next).
cbn [grade_layer]; unfold call_parts; cbn [carry loop_fee] in *.
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ injection E as <- _;congruence. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert(body_time:br<>Some crepSem.TimeOut)by(intros ->;injection E as <- _;congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid 24 C loops_p ltac:(lia) body_run body_ok body_time) as bound.
assert(paid:lower p sb+follows br 24+28<=24+tariff name+28*(crepSem.clock s-crepSem.clock mid)) by lia.
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price follows] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [follows crepSem.empty_locals crepSem.set_locals crepSem.clock]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u next Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok enough) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u next, crepSem.code s=code0 -> loop_fee tariff 28 p<=28 -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
grade_layer lower p s+follows r next<=carry tariff 28 p next+28*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u next C R cap_ok E ok enough;
pose proof(follows_le outcome next);
try solve [cbn [carry grade_layer crep_block_ticks];lia];
try solve [eapply call_segment; eassumption].
all: cbn [carry grade_layer loop_fee] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve [first [injection E as <- _ | destruct (crepSem.eval _ _) in E;injection E as <- _ | destruct (OPT_MMAP _ _) in E;injection E as <- _];cbn [follows crep_block_ticks];first[congruence|lia]].
all: try solve [lazymatch goal with |- context[crepLang.StoreGlob _ _]=>idtac | |-context[crepLang.Assign _ _]=>idtac end;repeat match type of E with
 | context [match ?e with _=>_ end]=>destruct e eqn:? in E
 | context [if ?e then _ else _]=>destruct e eqn:? in E end;
 injection E as <- _;cbn [follows crep_block_ticks];first[congruence|lia]].
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t next C R cap_ok run ok enough). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert(time1:o<>Some crepSem.TimeOut)by(intros ->;injection E as <- _;congruence).
pose proof (IHp1 _ _ _ (carry tariff 28 p2 next) C ltac:(lia) cap_ok A okay time1) as left.
destruct o; [injection E as <- <-;cbn [follows] in *;lia|].
cbn [follows] in left.
pose proof (crepSem.evaluate_clock _ _ _ _ A).
pose proof (crepSem.evaluate_clock _ _ _ _ E).
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize (IHp2 _ _ _ next cs ltac:(lia) ltac:(lia) E ok enough). lia.
- unfold branch_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; [specialize (IHp1 _ _ _ next C ltac:(lia) cap_ok E ok enough)|specialize (IHp2 _ _ _ next C ltac:(lia) cap_ok E ok enough)]; lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|generalize (28*(crepSem.clock s-crepSem.clock u)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [lia|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert(body_time:x<>Some crepSem.TimeOut)by(intros ->;injection E as <- _;congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st 24 C ltac:(lia) ltac:(lia) body body_ok body_time) as body_bound.
assert (paid : comparison_cost e+grade_layer lower p entry + follows x 24 <= 24+28*(crepSem.clock s-crepSem.clock st)) by lia.
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest follows] in *; try solve [injection E as <- <-;cbn [follows]; lia].
all: pose proof (small (crepLang.While e p) _ _ _ next cs R ltac:(lia) E ok enough) as more;
cbn [carry] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> loop_fee tariff 28 p<=28 ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
crep_steps p s<=carry tariff 28 p 0+28*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (execution_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u next C R cap_ok E ok enough; cbn [execution_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t cost0 H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok enough; unfold crep_steps; pose proof (all (N.to_nat (crepSem.clock s)) p s r u 0 C R ltac:(lia) E ok enough);lia.
Qed.
End Segments.
End Qz2e21.

Module Qz2e22.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1fa.

Import Qz1fb.
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz207 Qz2e21.
Definition segment_ok (f:funname*(list N * crepLang.prog 64)):bool:=
 let p:=crep_arith.simp_prog (snd(snd f)) in
 (carry tariff 28 p 24<=?24+tariff(fst f)) && (loop_fee tariff 28 p<=?28).
Lemma normalized_rate_sound ds : List.forallb segment_ok ds=true ->
 table_rate (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap ds)).
Proof.
 intros A name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
 destruct (ALOOKUP ds name) as [[args body]|] eqn:L;[|discriminate]. injection H as <- <-.
 apply ALOOKUP_In in L. rewrite List.forallb_forall in A.
 specialize(A _ L);apply Bool.andb_true_iff in A as [P R];split;apply N.leb_le;assumption.
Qed.
Theorem guest_loop_rate_value:List.forallb segment_ok FrontendCrep.crep=true.
Proof. vm_compute;reflexivity. Qed.
Example guest_top_zero:carry tariff 28 (crepLang.Call None (strlit "main") []:crepLang.prog 64) 0=0.
Proof. reflexivity. Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (guest_crep_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> r<>Some crepSem.TimeOut -> guest_entry_grade input mem k<=28*(k-crepSem.clock u).
Proof.
intros E ok enough. set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (normalized_rate_sound _ guest_loop_rate_value) as table.
eapply (crep_steps_bound _ table (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)); [|apply N.le_0_l|exact run|exact ok|exact enough].
unfold priced_crep_state; cbn [crepSem.code crepSem.set_code]. change (crepSem.code s) with (crepSem.code (guest_crep_initial input mem)).
rewrite guest_crep_code; reflexivity.
Qed.
End Qz2e22.

Module Qz2e23.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.

Import Qz20a.

Import Qz22a Qz22b.


(** The interface of the Stack to Lab step: a Lab ticks for each Stack clock
    tick and b more.  Everything downstream is stated for any a and b. *)



(** The old constants satisfy it. *)
End Qz2e23.

Module Qz2e24.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1.
Import ZArith.

(** Signed prices per outcome.  A clock tick of Stack pays R extra Lab ticks;
    a segment that needs fewer returns the rest as credit to its caller.
    An absent entry says that the outcome cannot happen. *)
Record price := mk_price {
p_next : option Z; p_return : option Z; p_raise : option Z; p_halt : option Z;
p_break : list (option Z); p_continue : list (option Z) }.

Definition level (l:list (option Z)) (k:N) : option Z := List.nth (N.to_nat k) l None.
Definition charge {a} (P:price) (r:option (result a)) : option Z :=
match r with
| None=>p_next P
| Some(Result _)=>p_return P
| Some(Exception _)=>p_raise P
| Some(stackSem.Halt _) | Some(FinalFFI _)=>p_halt P
| Some(stackSem.Break k)=>level (p_break P) k
| Some(stackSem.Continue k)=>level (p_continue P) k
| Some TimeOut | Some Error=>None end.

Definition nothing := mk_price None None None None [] [].
Definition only_next z := mk_price (Some z) None None None [] [].

Definition zmax (x y:option Z) := match x,y with
| Some a,Some b=>Some(Z.max a b) | Some a,None | None,Some a=>Some a | None,None=>None end.
Fixpoint lmax (x y:list (option Z)) := match x,y with
| a::x,b::y=>zmax a b::lmax x y | [],l | l,[]=>l end.
Definition pmax P Q := mk_price (zmax (p_next P) (p_next Q)) (zmax (p_return P) (p_return Q))
(zmax (p_raise P) (p_raise Q)) (zmax (p_halt P) (p_halt Q))
(lmax (p_break P) (p_break Q)) (lmax (p_continue P) (p_continue Q)).
Definition zshift (d:Z) := option_map (Z.add d).
Definition pshift d P := mk_price (zshift d (p_next P)) (zshift d (p_return P)) (zshift d (p_raise P))
(zshift d (p_halt P)) (List.map (zshift d) (p_break P)) (List.map (zshift d) (p_continue P)).
Definition no_next P := mk_price None (p_return P) (p_raise P) (p_halt P) (p_break P) (p_continue P).
(** Continue with Q after a normal end of P. *)
Definition pthen P Q := match p_next P with
| Some d=>pmax (no_next P) (pshift d Q) | None=>P end.

Section Credit.
Context {a : N} {c ffi_t : Type}.

Definition spent (s u:stackSem.state a c ffi_t) : Z := Z.of_N (clock s)-Z.of_N (clock u).

(** Same data as flat_price, but the witness ck obeys the entry of the outcome,
    runs that time out are left out, and a base may be negative. *)
Definition credited (R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) : Prop :=
forall (t:bool) r s2 n l cs bs t1,
evaluate x=(r,s2) -> r<>SOME Error -> r<>SOME TimeOut -> state_rel (snd x) t1 ->
call_args (fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->
code_installed (pc t1) (append (FST (flatten t (fst x) n l cs bs))) (labSem.code t1) ->
EVERY (fun k=>IS_SOME (loc_to_pc n k (labSem.code t1))) (cs++bs++[0]) ->
exists b ck t2, charge P r=Some b /\ (Z.of_N ck<=b+R*spent (snd x) s2)%Z /\
(halt_view r<>None -> clock s2<=labSem.clock t2) /\
fc_post r s2 t1 t2 ck (append (FST (flatten t (fst x) n l cs bs))) n cs bs.

(** Signatures of functions: the price of the whole body, entered after the
    clock tick of the call has been taken. *)
Definition signature := N -> option price.
Definition body_ok R (sig:signature) (s:stackSem.state a c ffi_t) p :=
forall i, lookup i (code s)=Some p -> exists P, sig i=Some P /\ credited R P (p,s).
End Credit.

(** Order: Q allows whatever P allows. *)
Definition zle (x y:option Z) := match x,y with
| None,_=>True | Some a,Some b=>(a<=b)%Z | Some _,None=>False end.
Definition ple (P Q:price) := zle (p_next P) (p_next Q) /\ zle (p_return P) (p_return Q) /\
zle (p_raise P) (p_raise Q) /\ zle (p_halt P) (p_halt Q) /\
(forall k,zle (level (p_break P) k) (level (p_break Q) k)) /\
(forall k,zle (level (p_continue P) k) (level (p_continue Q) k)).

Lemma charge_mono {a} P Q (r:option (result a)) b : ple P Q -> charge P r=Some b ->
exists d,charge Q r=Some d /\ (b<=d)%Z.
Proof.
intros (N1 & T & S1 & H & B & K) E.
assert (go:forall x y,zle x y -> x=Some b -> exists d,y=Some d /\ (b<=d)%Z)
by (intros x y L ->; destruct y as [d|]; [exists d; auto|contradiction]).
destruct r as [[]|]; cbn [charge] in E|-*; try discriminate E; eauto.
Qed.
Lemma credited_mono {a c F} R P Q (x:prog a*stackSem.state a c F) :
ple P Q -> credited R P x -> credited R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct (H t r s2 n l cs bs t1 A B C D E G I) as (b & ck & t2 & X & Y & Z0).
destruct (charge_mono _ _ _ _ L X) as (d & X' & le). exists d,ck,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
(** Every block priced by the old theorem has the same price at each outcome. *)
Lemma credited_flat {a c F} R (P:price) d (x:prog a*stackSem.state a c F) : (0<=R)%Z ->
flat_price d x -> (forall r s2,evaluate x=(r,s2) -> r<>Some Error -> r<>Some TimeOut ->
exists b,charge P r=Some b /\ (Z.of_N d<=b)%Z) -> credited R P x.
Proof.
intros pos H cover t r s2 n l cs bs t1 A B C D E G I.
destruct (H t r s2 n l cs bs t1 A B D E G I) as (ck & t2 & le & rest).
destruct (cover r s2 A B C) as (b & Eb & big). exists b,ck,t2.
split;[exact Eb|split;[|exact rest]].
pose proof (evaluate_clock _ _ _ _ (eq_trans (f_equal evaluate (eq_sym (surjective_pairing x))) A)) as M.
unfold spent. nia.
Qed.
End Qz2e24.

Module Qz2e25.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1.
Import ZArith.
Import Qz2e24.

(** Price rules of the flattened Stack language.  A cost counts Lab
    instructions beyond the ones paid by the Stack clock, minus R for each
    Stack clock tick. *)
Definition only_return z := mk_price None (Some z) None None [] [].
Definition only_raise z := mk_price None None (Some z) None [] [].
Definition only_halt z := mk_price None None None (Some z) [] [].
Definition at_level (k:N) z := List.repeat (@None Z) (N.to_nat k) ++ [Some z].
Definition only_break k z := mk_price None None None None (at_level k z) [].
Definition only_continue k z := mk_price None None None None [] (at_level k z).
Definition next_plus d P := mk_price (zshift d (p_next P)) (p_return P) (p_raise P) (p_halt P)
(p_break P) (p_continue P).

(** The flag that flatten returns: no fall-through. *)
Fixpoint noret {a} (p:prog a) : bool := match p with
| stackLang.Halt _ | Raise _ | Return _ | stackLang.Break _ | stackLang.Continue _
| RawCall _ | Call None _ _ => true
| Seq x y=>noret x || noret y
| If _ _ _ x y=>noret x && noret y
| Call (Some(q,_)) _ None=>noret q
| Call (Some(q,_)) _ (Some(h,_))=>noret q && noret h
| _=>false end%bool.

(** One conditional jump for both branches.  The second branch needs a jump
    over the first when neither is empty and both can fall through. *)
Definition if_rule {a} (x y:prog a) P Q :=
if (is_Skip x && is_Skip y)%bool then pmax P Q else
pmax (pshift 1 P) (pshift 1 (if (is_Skip x || is_Skip y || noret x || noret y)%bool then Q else next_plus 1 Q)).

(** A round of the loop ends with a clock tick, so it must cost at most R. *)
Definition loop_rule (R:Z) B : option price :=
let ok := match zmax (p_next B) (level (p_continue B) 0) with Some d=>(d<=?R)%Z | None=>true end in
if ok then Some (mk_price (level (p_break B) 0) (p_return B) (p_raise B) (p_halt B)
(List.tl (p_break B)) (List.tl (p_continue B))) else None.

(** F is the price of the callee's body, after the tick of the call. *)
Definition tail_rule (R:Z) F := mk_price None (zshift (-R) (p_return F)) (zshift (-R) (p_raise F))
(zshift (-R) (p_halt F)) [] [].
Definition lower_rule R F := pmax (only_next 1) (tail_rule R F).
Definition after (d:option Z) Q := match d with Some z=>pshift z Q | None=>nothing end.
Definition call_rule (R:Z) F Q (H:option price) :=
let E := zshift (1-R) in
let ends := mk_price None None (match H with None=>E (p_raise F) | Some _=>None end) (E (p_halt F)) [] [] in
pmax ends (match H with
| None=>after (E (p_return F)) Q
| Some K=>pmax (after (E (p_return F)) (next_plus 1 Q)) (after (E (p_raise F)) K) end).

(** Signatures: whole function bodies, the part after the first Seq for
    RawCall, and one price for every target of a jump through a register. *)
Record table := mk_table { whole : N -> option price; raw : N -> option price; any : option price }.
Definition target (T:table) (d:(N+N)%type) := match d with inl i=>whole T i | inr _=>any T end.
Definition bind {A B} (x:option A) (f:A->option B) := match x with Some a=>f a | None=>None end.

Fixpoint cost {a} (R:Z) (T:table) (p:prog a) : option price := match p with
| Skip=>Some (only_next 0)
| stackLang.Inst _ | stackLang.LocValue _ _ _ | CodeBufferWrite _ _=>Some (only_next 1)
| Tick=>Some (only_next (-R))
| ShMemOp _ _ _=>Some (mk_price (Some (-R)%Z) None None (Some 0%Z) [] [])
| FFI _ _ _ _ _ _=>Some (mk_price (Some 2%Z) None None (Some 2%Z) [] [])
| stackLang.Halt _=>Some (only_halt 1)
| Return _=>Some (only_return 1)
| Raise _=>Some (only_raise 1)
| stackLang.Break k=>Some (only_break k 1)
| stackLang.Continue k=>Some (only_continue k 0)
| Seq x y=>bind (cost R T x) (fun P=>bind (cost R T y) (fun Q=>Some (pthen P Q)))
| If _ _ _ x y=>bind (cost R T x) (fun P=>bind (cost R T y) (fun Q=>Some (if_rule x y P Q)))
| Loop x=>bind (cost R T x) (loop_rule R)
| Call None d None=>bind (target T d) (fun F=>Some (tail_rule R F))
| Call None _ (Some _)=>None
| RawCall i=>bind (raw T i) (fun F=>Some (tail_rule R F))
| JumpLower _ _ i=>bind (whole T i) (fun F=>Some (lower_rule R F))
| Call (Some(q,_)) d h=>bind (target T d) (fun F=>bind (cost R T q) (fun Q=>
match h with None=>Some (call_rule R F Q None)
| Some(k,_)=>bind (cost R T k) (fun K=>Some (call_rule R F Q (Some K))) end))
| _=>None end.

(** What a checked table means for one function. *)
Definition covers {a} R T i (p:prog a) :=
(exists C P,cost R T p=Some C /\ whole T i=Some P /\ ple C P /\ (forall A,any T=Some A -> ple P A)) /\
(forall x y F,p=Seq x y -> raw T i=Some F -> exists C,cost R T y=Some C /\ ple C F).

Definition credited_state {a c F} R T (s:stackSem.state a c F) :=
(forall i p,lookup i (code s)=Some p -> covers R T i p) /\
(forall n,FST(SND(compile_oracle s n))=[]).
End Qz2e25.

Module Qz2e26.
Import ZArith NArith List Bool Lia.
Import Base.
Import stackLang stack_to_lab.
Import Qz2e24 Qz2e25.
Import ListNotations.
Open Scope Z_scope.

(** * One entry *)
Lemma zle_refl x : zle x x.
Proof. destruct x; cbn; [lia|exact I]. Qed.
Lemma zle_trans x y z : zle x y -> zle y z -> zle x z.
Proof. destruct x,y,z; cbn; try tauto; lia. Qed.















(** * Levels of break and continue *)






Lemma level_tl x k : level (List.tl x) k=level x (N.succ k).
Proof.
unfold level; rewrite N2Nat.inj_succ; destruct x; [destruct (N.to_nat k)|]; reflexivity.
Qed.



(** * Prices *)
Lemma ple_refl P : ple P P.
Proof. repeat split; intros; apply zle_refl. Qed.
Lemma ple_trans P Q S : ple P Q -> ple Q S -> ple P S.
Proof.
intros (A & B & C & D & E & F) (A' & B' & C' & D' & E' & F').
repeat split; intros; eapply zle_trans; eauto.
Qed.

























(** * Rules *)




(** A smaller body passes whenever a larger one does. *)








Definition ole (x y:option price) := match x,y with
| None,None=>True | Some P,Some Q=>ple P Q | _,_=>False end.



(** * Tables: T prices everything that U prices, and no higher *)








Lemma bind_some {A B} (x:option A) (f:A->option B) b : bind x f=Some b -> exists a,x=Some a /\ f a=Some b.
Proof. destruct x as [a|]; cbn; [exists a; auto|discriminate]. Qed.


Ltac exact_cost := intros D E; exists D; split; [exact E|apply ple_refl].
End Qz2e26.

Module Qz2e27.
Import ZArith NArith List Bool Lia FMapPositive.
Import Base.
Import alist sptree.
Import stackLang.
Import Qz2e24 Qz2e25 Qz2e26.
Import ListNotations.
Open Scope Z_scope.

(** * Deciding the order *)
Definition zleb (x y:option Z) := match x,y with
| None,_=>true | Some a,Some b=>a<=?b | Some _,None=>false end.
Fixpoint lleb (x y:list (option Z)) := match x,y with
| [],_=>true | a::x,[]=>zleb a None && lleb x [] | a::x,b::y=>zleb a b && lleb x y end%bool.
Definition pleb P Q := (zleb (p_next P) (p_next Q) && zleb (p_return P) (p_return Q) &&
zleb (p_raise P) (p_raise Q) && zleb (p_halt P) (p_halt Q) &&
lleb (p_break P) (p_break Q) && lleb (p_continue P) (p_continue Q))%bool.

Lemma zleb_ok x y : zleb x y=true <-> zle x y.
Proof.
destruct x,y; cbn; try (split; [intros _; exact I|reflexivity]); [apply Z.leb_le|].
split; [discriminate|contradiction].
Qed.
Lemma lleb_ok x y : lleb x y=true <-> forall k,zle (level x k) (level y k).
Proof.
assert (nat_form:lleb x y=true <-> forall n,zle (List.nth n x None) (List.nth n y None)).
{ induction x as [|a x IH] in y|-*.
- split; [|reflexivity]; intros _ n; destruct n; exact I.
- destruct y as [|b y]; cbn [lleb]; rewrite andb_true_iff, zleb_ok, IH; split.
+ intros (A & B) n; destruct n as [|n]; [exact A|].
specialize (B n); destruct n; exact B.
+ intros H; split; [exact (H 0%nat)|]; intros n; specialize (H (S n)); destruct n; exact H.
+ intros (A & B) n; destruct n as [|n]; [exact A|exact (B n)].
+ intros H; split; [exact (H 0%nat)|]; intros n; exact (H (S n)). }
rewrite nat_form; unfold level; split; intros H n; [apply H|].
specialize (H (N.of_nat n)); rewrite Nat2N.id in H; exact H.
Qed.
Lemma pleb_ok P Q : pleb P Q=true <-> ple P Q.
Proof. unfold pleb, ple; rewrite !andb_true_iff, !zleb_ok, !lleb_ok; tauto. Qed.
Lemma pleb_sound P Q : pleb P Q=true -> ple P Q.
Proof. apply pleb_ok. Qed.

(** * Table data
    One row for each function: number, price of the whole body and, if some
    RawCall enters it, the price of the part after its first Seq. *)
Definition row := (N*price*option price)%type.
Record table_data := mk_data { rows : list row; any_price : option price }.
(** Price of a body with the given return, raise and halt entries. *)
Definition body r x h := mk_price None r x h [] [].

Definition index := PositiveMap.t (price*option price).
Definition index_of (l:list row) : index :=
List.fold_right (fun '(i,P,F) m=>PositiveMap.add (N.succ_pos i) (P,F) m) (PositiveMap.empty _) l.
Definition table_of (d:table_data) : table :=
let m := index_of (rows d) in
mk_table (fun i=>match PositiveMap.find (N.succ_pos i) m with Some(P,_)=>Some P | None=>None end)
(fun i=>match PositiveMap.find (N.succ_pos i) m with Some(_,F)=>F | None=>None end) (any_price d).

(** * The check of one function *)
Definition below (x y:option price) := match x,y with Some C,Some P=>pleb C P | _,_=>false end.
Definition under_any (x y:option price) := match x,y with
| Some P,Some A=>pleb P A | Some _,None=>true | None,_=>false end.
Definition check_raw {a} R T (F:option price) (p:prog a) := match F,p with
| Some F,Seq _ y=>below (cost R T y) (Some F) | _,_=>true end.
Definition check_one {a} R T (f:N*prog a) : bool := let '(i,p) := f in
(below (cost R T p) (whole T i) && under_any (whole T i) (any T) && check_raw R T (raw T i) p)%bool.
Definition check_table {a} R (d:table_data) (ds:list (N*prog a)) : bool :=
let T := table_of d in List.forallb (check_one R T) ds.

Lemma below_sound x y : below x y=true -> exists C P,x=Some C /\ y=Some P /\ ple C P.
Proof.
destruct x as [C|],y as [P|]; cbn; try discriminate.
intros H; exists C,P; auto using pleb_sound.
Qed.




(** Lists checked in parts, in separate files if need be. *)



(** Functions that fail, to correct generated data. *)



(** * Small programs *)
Section Tests.
Let t : prog 64 := Tick.
Let sk : prog 64 := Skip.
Let loop : prog 64 := Loop (Seq t (stackLang.Continue 0)).
Let far : prog 64 := Loop (Loop (stackLang.Break 1)).
Let f0 : prog 64 := Seq (stackLang.LocValue 1 2 3) (Return 0).
Let f1 : prog 64 := Seq t (Call (Some(sk,(0,(1,1)))) (inl 0) None)%N.
Let f2 : prog 64 := Seq f1 (RawCall 0)%N.
Let f3 : prog 64 := Call None (inr 5)%N None.
Let ds := [(0,f0);(1,Seq f1 (Return 0));(2,f2);(3,f3)]%N.
Let ret z := body (Some z) None None.
Let good := mk_data [(0%N,ret 2,Some (ret 1));(1%N,ret (-6),None);(2%N,ret (-11),None);(3%N,ret 3,None)] (Some (ret 8)).




(** One entry too low (twice), a missing row, a raw price too low, no raw price, any too low, no any. *)
Let bad l A := check_table 5 (mk_data l A) ds.


Example loops : cost 5 (table_of good) loop=Some nothing /\ cost (-6) (table_of good) loop=None /\
cost 5 (table_of good) far=Some (only_next 1).
Proof. vm_compute; repeat split; reflexivity. Qed.


End Tests.
End Qz2e27.

Module Qz2e28.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25.
Import ZArith.
Open Scope N_scope.

(** How the prices of an outcome follow the operations on prices. *)
Lemma level_lmax x y k : level (lmax x y) k=zmax (level x k) (level y k).
Proof.
unfold level. generalize (N.to_nat k); clear k; intros k. revert y k.
induction x as [|u x IH]; intros [|v y] [|k]; cbn; try reflexivity;
try (destruct u; reflexivity); try (destruct v; reflexivity); try apply IH.
all: match goal with |- context [List.nth ?i ?m None]=>destruct (List.nth i m None); reflexivity end.
Qed.
Lemma level_map_shift d x k : level (List.map (zshift d) x) k=zshift d (level x k).
Proof.
unfold level. generalize (N.to_nat k); clear k; intros k. revert k.
induction x as [|u x IH]; intros [|k]; cbn; try reflexivity. apply IH.
Qed.
Lemma level_at_same k z : level (at_level k z) k=Some z.
Proof. unfold level,at_level. induction (N.to_nat k); [reflexivity|exact IHn]. Qed.

Lemma charge_pmax {a} P Q (r:option (result a)) : charge (pmax P Q) r=zmax (charge P r) (charge Q r).
Proof. destruct r as [[]|]; try reflexivity; apply level_lmax. Qed.
Lemma charge_pshift {a} d P (r:option (result a)) : charge (pshift d P) r=zshift d (charge P r).
Proof. destruct r as [[]|]; try reflexivity; apply level_map_shift. Qed.
Lemma zmax_left x y b : x=Some b -> exists d,zmax x y=Some d /\ (b<=d)%Z.
Proof. intros ->. destruct y as [e|]; eexists; (split; [reflexivity|lia]). Qed.
Lemma zmax_right x y b : y=Some b -> exists d,zmax x y=Some d /\ (b<=d)%Z.
Proof. intros ->. destruct x as [e|]; eexists; (split; [reflexivity|lia]). Qed.

Lemma charge_left {a} P Q (r:option (result a)) b : charge P r=Some b ->
exists d,charge (pmax P Q) r=Some d /\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_left. Qed.
Lemma charge_right {a} P Q (r:option (result a)) b : charge Q r=Some b ->
exists d,charge (pmax P Q) r=Some d /\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_right. Qed.
Lemma charge_no_next {a} P (x:result a) : charge (no_next P) (Some x)=charge P (Some x).
Proof. destruct x; reflexivity. Qed.
Lemma charge_next_plus {a} z P (r:option (result a)) b : charge P r=Some b ->
charge (next_plus z P) r=Some (match r with None=>z+b | Some _=>b end)%Z.
Proof. destruct r as [[]|]; cbn; intros E; rewrite ?E; try reflexivity; exact E. Qed.

Lemma charge_then_stop {a} P Q (x:result a) b : charge P (Some x)=Some b ->
exists d,charge (pthen P Q) (Some x)=Some d /\ (b<=d)%Z.
Proof.
intros E. unfold pthen. destruct (p_next P); [|exists b; split; [exact E|lia]].
apply charge_left. rewrite charge_no_next. exact E.
Qed.
Lemma charge_then_next {a} P Q (r:option (result a)) b e : p_next P=Some b -> charge Q r=Some e ->
exists d,charge (pthen P Q) r=Some d /\ (b+e<=d)%Z.
Proof.
intros E F. unfold pthen. rewrite E. apply charge_right. rewrite charge_pshift,F. reflexivity.
Qed.

Lemma charge_if_left {a} (x y:prog a) P Q (r:option (result a)) b : (is_Skip x && is_Skip y)%bool=false ->
charge P r=Some b -> exists d,charge (if_rule x y P Q) r=Some d /\ (1+b<=d)%Z.
Proof. intros S E. unfold if_rule. rewrite S. apply charge_left. rewrite charge_pshift,E. reflexivity. Qed.
Lemma charge_if_right {a} (x y:prog a) P Q (r:option (result a)) b : (is_Skip x && is_Skip y)%bool=false ->
charge Q r=Some b -> exists d,charge (if_rule x y P Q) r=Some d /\ (1+b<=d)%Z /\
((is_Skip x || is_Skip y || noret x || noret y)%bool=false -> r=None -> (2+b<=d)%Z).
Proof.
intros S E. unfold if_rule. rewrite S.
destruct (is_Skip x || is_Skip y || noret x || noret y)%bool.
- destruct (charge_right (pshift 1 P) (pshift 1 Q) r (1+b)) as (d & D & le);
[rewrite charge_pshift,E; reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct (charge_right (pshift 1 P) (pshift 1 (next_plus 1 Q)) r (1+match r with None=>1+b | Some _=>b end)) as (d & D & le);
[rewrite charge_pshift,(charge_next_plus _ _ _ _ E); reflexivity|].
exists d. split; [exact D|]. split; [destruct r; lia|intros _ ->; lia].
Qed.

(** flatten returns exactly this flag. *)
Theorem flatten_noret {a} (p:prog a) : forall t n l cs bs,
FST (SND (flatten t p n l cs bs))=noret p.
Proof.
induction p as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]
using prog_nested_ind; intros t n l cs bs; cbn [flatten noret].
- destruct ret as [[p1 [lr [l1 l2]]]|]; [|reflexivity]. specialize (Hr p1 _ eq_refl).
specialize (Hr false n l cs bs). destruct (flatten false p1 n l cs bs) as [xs [nr1 m1]].
cbn in Hr. destruct h as [[p2 [k1 k2]]|]; [|exact Hr].
specialize (Hh p2 _ eq_refl false n m1 cs bs). destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]].
cbn in Hh |- *. rewrite Hr,Hh. reflexivity.
- specialize (IH1 false n l cs bs). destruct (flatten false p1 n l cs bs) as [xs [nr1 m1]].
specialize (IH2 false n m1 cs bs). destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]].
cbn in IH1,IH2. subst. destruct t; reflexivity.
- specialize (IH1 false n l cs bs). destruct (flatten false p1 n l cs bs) as [xs [nr1 m1]].
specialize (IH2 false n m1 cs bs). destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]].
cbn in IH1,IH2. destruct (is_Skip p1) eqn:S1.
{ apply is_Skip_true in S1. subst p1. cbn [noret]. destruct (is_Skip p2); reflexivity. }
destruct (is_Skip p2) eqn:S2.
{ apply is_Skip_true in S2. subst p2. cbn [noret]. rewrite Bool.andb_false_r. reflexivity. }
subst. destruct (noret p1),(noret p2); reflexivity.
- destruct (flatten false p n (l+2) (l::cs) (l+1::bs)) as [xs [nr1 m1]]. reflexivity.
- destruct p; try reflexivity; contradiction Hp.
Qed.
End Qz2e28.

Module Qz2e29.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e28.
Import ZArith.
Open Scope N_scope.

Section Blocks.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.


(** Decide which outcomes a leaf can have. *)
Ltac outcomes :=
let r := fresh "r" in let u := fresh "u" in let E := fresh "E" in
intros r u E ? ?; rewrite evaluate_eqn in E; cbn [evaluate_body] in E;
repeat match type of E with context [match ?x with _=>_ end]=>destruct x end;
injection E as <- <-; try congruence.

Lemma credited_Skip R s : (0<=R)%Z -> credited R (only_next 0) (Skip,s).
Proof.
intros pos. apply (credited_flat R _ 0); [exact pos|apply flat_Skip|]. outcomes.
all: exists 0%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Inst R i s : (0<=R)%Z -> credited R (only_next 1) (stackLang.Inst i,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Inst|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_LocValue R r l1 l2 s : (0<=R)%Z -> credited R (only_next 1) (stackLang.LocValue r l1 l2,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_LocValue|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_CodeBufferWrite R r1 r2 s : (0<=R)%Z -> credited R (only_next 1) (CodeBufferWrite r1 r2,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_CodeBufferWrite|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_FFI R i p1 l1 p2 l2 ret s : (0<=R)%Z -> credited R (mk_price (Some 2%Z) None None (Some 2%Z) [] []) (FFI i p1 l1 p2 l2 ret,s).
Proof.
intros pos. apply (credited_flat R _ 2); [exact pos|apply flat_FFI|]. outcomes.
all: exists 2%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Halt R v s : (0<=R)%Z -> credited R (only_halt 1) (stackLang.Halt v,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Halt|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Return R v s : (0<=R)%Z -> credited R (only_return 1) (Return v,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Return|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Raise R v s : (0<=R)%Z -> credited R (only_raise 1) (Raise v,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Raise|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Break R k s : (0<=R)%Z -> credited R (only_break k 1) (stackLang.Break k,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Break|]. outcomes.
all: exists 1%Z; (split; [apply level_at_same|lia]).
Qed.
Lemma credited_Continue R k s : (0<=R)%Z -> credited R (only_continue k 0) (stackLang.Continue k,s).
Proof.
intros pos. apply (credited_flat R _ 0); [exact pos|apply flat_Continue|]. outcomes.
all: exists 0%Z; (split; [apply level_at_same|lia]).
Qed.

(** The clock tick itself pays for the Lab instruction and leaves R. *)
Lemma credited_Tick R s : credited R (only_next (-R)) (Tick,s).
Proof.
intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc. pose proof (sr_failed _ _ Hs) as Hf.
destruct (clock s =? 0) eqn:Ec; injection He as <- <-; [congruence|].
apply N.eqb_neq in Ec. exists (-R)%Z, 0, (inc_pc (labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent; cbn [clock dec_clock set_clock]; replace (Z.of_N (clock s)-Z.of_N (clock s-1))%Z with 1%Z by lia; lia|].
split; [intros nz; exfalso; apply nz; reflexivity|]. unfold fc_post.
cbn [halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
- intros ck1. rewrite (lev_inst _ asm.Skip [] 0); [|cbn; lia|eassumption].
cbn [asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
change (labSem.set_clock (labSem.clock (inc_pc (labSem.dec_clock t1)) + ck1) (inc_pc (labSem.dec_clock t1)))
with (labSem.set_clock (labSem.clock t1 - 1 + ck1) (inc_pc t1)).
f_equal. f_equal. lia.
- split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), state_rel_dec_clock, Hs.
Qed.

(** A shared memory access that returns ticks the clock once. *)
Lemma credited_ShMemOp R op r0 ad0 s : (0<=R)%Z ->
credited R (mk_price (Some (-R)%Z) None None (Some 0%Z) [] []) (ShMemOp op r0 ad0,s).
Proof.
intros pos t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
pose proof (evaluate_clock _ _ _ _ He) as less. destruct ad0 as [ad w]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite word_exp_addr in He.
destruct (FLOOKUP (regs s) ad) as [[v|]|] eqn:Ead; try (injection He as <- <-; congruence).
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0; [injection He as <- <-; congruence|].
apply N.eqb_neq in Ec0. pose proof (shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr) as Hok.
unfold shm_ok in Hok. destruct r as [x|].
- destruct x; try contradiction. destruct Hok as [Hsh Hf].
exists 0%Z, 0, t1. split; [reflexivity|]. split; [unfold spent; nia|]. split; [intros _; lia|]. cbn [fc_post halt_view]. split.
+ rewrite N.add_0_r, lset_clock_same. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|lia|eassumption].
rewrite Hsh. reflexivity.
+ rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as (f & l' & t' & Hsh & Hsr & Hpc & Hcd & Hck & R1 & R2 & R3 & R4 & R5).
assert (Hc2 : labSem.clock t'=clock s2) by exact (sr_clock _ _ Hsr).
exists (-R)%Z, 0, (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')).
split; [reflexivity|]. split; [unfold spent; replace (Z.of_N (clock s)-Z.of_N (clock s2))%Z with 1%Z by lia; lia|].
split; [intros bad; contradiction bad; reflexivity|].
cbn [fc_post halt_view OPTION_MAP]. post_split; try assumption.
+ intros ck1. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|cbn; lia|eassumption].
rewrite share_mem_op_set_clock, Hsh. cbn beta iota. rewrite lset_io_clock.
cbn [io_fp_regs io_regs labSem.set_clock].
change (labSem.clock (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')))
with (labSem.clock t').
f_equal. f_equal. lia.
+ cbn. rewrite Hcd. apply isPREFIX_REFL.
+ split; [|exact Hsr]. cbn [pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.

Definition leaf (p:prog a) : bool := match p with
| Skip | stackLang.Inst _ | stackLang.LocValue _ _ _ | CodeBufferWrite _ _ | Tick | ShMemOp _ _ _
| FFI _ _ _ _ _ _ | stackLang.Halt _ | Return _ | Raise _ | stackLang.Break _ | stackLang.Continue _=>true
| _=>false end.
Theorem credited_leaf R T p P s : (0<=R)%Z -> leaf p=true -> cost R T p=Some P -> credited R P (p,s).
Proof.
intros pos L E. destruct p; cbn [leaf] in L; try discriminate L; cbn [cost] in E; injection E as <-;
first [apply credited_Skip|apply credited_Inst|apply credited_LocValue|apply credited_CodeBufferWrite
|apply credited_Tick|apply credited_ShMemOp|apply credited_FFI|apply credited_Halt|apply credited_Return
|apply credited_Raise|apply credited_Break|apply credited_Continue]; exact pos.
Qed.
End Blocks.
End Qz2e29.

Module Qz2e2a.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e28.
Import ZArith.
Open Scope N_scope.

Section Sequence.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Theorem credited_seq R P Q c1 c2 s : credited R P (c1,s) ->
(forall u, evaluate(c1,s)=(None,u) -> credited R Q (c2,u)) -> credited R (pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He.
destruct (evaluate (c1, s)) as [res1 s1] eqn:E1.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [flatten] in Hci.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
assert (Hci1 : code_installed (pc t1) (append xs) (labSem.code t1) /\
code_installed (pc t1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH (FILTER (negb ∘ is_Label) (append (FST (if t then
(Append (Append xs (List [Label n 1 0])) ys, (nr1 || nr2, m2))
else (Append xs ys, (nr1 || nr2, m2)))))) =
LENGTH (FILTER (negb ∘ is_Label) (append xs)) + LENGTH (FILTER (negb ∘ is_Label) (append ys))).
{ destruct t; cbn [FST fst] in Hci |- *; rewrite ?append_Append, ?append_List in Hci |- *;
rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
apply code_installed_append_imp in Hci as [Hx Hy]; (split; [exact Hx|]);
[cbn [code_installed is_Label] in Hy; destruct Hy as [_ Hy]|];
(split; [exact Hy|]); rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|]; reflexivity. }
destruct Hci1 as (Hx & Hy & Hlen).
destruct res1 as [x|].
- injection He as <- <-.
destruct (first false (SOME x) s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (b1 & ck & t2 & price1 & B & remain & Hp).
destruct (charge_then_stop P Q x b1 price1) as (d & price & le).
exists d, ck, t2. split; [exact price|]. split; [cbn [snd] in B; lia|]. split; [exact remain|]. cbn [fst snd] in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
- destruct (first false NONE s1 n l cs bs t1 E1 ltac:(discriminate) ltac:(discriminate) Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (b1 & ck & t2 & price1 & B & remain & Hp1).
cbn [fst snd] in Hp1. rewrite F1 in Hp1. cbn [FST fst] in Hp1. pose proof Hp1 as Hp1'.
cbn [fc_post halt_view OPTION_MAP] in Hp1'.
destruct Hp1' as (_ & F1' & F2' & F3' & F4' & F5' & Hpre & Hpc & Hs1).
assert (Hci2 : code_installed (pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact (code_installed_isPREFIX _ _ _ _ (conj Hy Hpre)). }
assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) (cs ++ bs ++ [0])).
{ exact (every_is_some_loc_to_pc_prefix n _ _ _ (conj Hev Hpre)). }
rewrite <- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct (second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn [fst snd]; rewrite F2; exact Hci2) Hev2)
as (b2 & ck' & t3 & price2 & B2 & remain2 & Hp2).
cbn [fst snd] in Hp2. rewrite F2 in Hp2. cbn [FST fst] in Hp2.
destruct (charge_then_next P Q r b1 b2 price1 price2) as (d & price & le).
exists d, (ck + ck'), t3. split; [exact price|]. split; [cbn [snd] in B,B2; unfold spent in *; lia|]. split; [exact remain2|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn [fst flatten]. rewrite F1, F2. exact Hlen.
Qed.
End Sequence.
End Qz2e2a.

Module Qz2e2b.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e28.
Import ZArith.
Open Scope N_scope.

Section Conditional.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Lemma skip_price R P p s t1 n cs bs : credited R P (p,s) -> state_rel s t1 ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) (cs ++ bs ++ [0]) ->
is_Skip p=true -> exists e,p_next P=Some e /\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct (H false None s n 0 cs bs t1 (evaluate_Skip s) ltac:(discriminate) ltac:(discriminate) Hs eq_refl Logic.I Hev)
as (e & ck & t2 & E & le & _). exists e. split; [exact E|]. unfold spent in le. cbn [snd] in le. lia.
Qed.

Theorem credited_if R P Q cmp r1 ri c1 c2 s : credited R P (c1,s) -> credited R Q (c2,s) ->
credited R (if_rule c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var r1 s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm ri s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Eb; [|injection He as <- <-; congruence].
assert (Rx : read_reg r1 t1 = x) by (unfold get_var in Ex; exact (sr_regs _ _ _ _ Hs Ex)).
assert (Ry : reg_imm ri t1 = y) by exact (state_rel_get_var_imm _ _ _ _ (conj Hs Ey)).
assert (Ecmp : wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME b) by (rewrite Rx, Ry; exact Eb).
assert (Encmp : wordSem.word_cmp (negate cmp) (read_reg r1 t1) (reg_imm ri t1) = SOME (negb b))
by (rewrite word_cmp_negate, Ecmp; reflexivity).
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [fst flatten] in Hci |- *.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
pose proof (flatten_noret c1 false n l cs bs) as flag1. rewrite F1 in flag1. cbn [FST SND fst snd] in flag1.
pose proof (flatten_noret c2 false n m1 cs bs) as flag2. rewrite F2 in flag2. cbn [FST SND fst snd] in flag2.
pose proof (skip_price R P c1 s t1 n cs bs first Hs Hev) as skip1.
pose proof (skip_price R Q c2 s t1 n cs bs second Hs Hev) as skip2.
assert (IH1 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append xs) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c1, s) = (r, s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge (if_rule c1 c2 P Q) r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append xs) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (first false r s2 n l cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca1)
ltac:(cbn [fst]; rewrite F1; exact Hc') Hv') as (e & ck & t2 & price & bound & remaining & Hp).
cbn [fst] in Hp. cbn [snd] in bound. rewrite F1 in Hp.
destruct (is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists (1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct (charge_if_left c1 c2 P Q r e both price) as (d & D & le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert (IH2 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append ys) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c2, s) = (r, s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge (if_rule c1 c2 P Q) r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z /\
((is_Skip c1 || is_Skip c2 || noret c1 || noret c2)%bool=false -> r=None -> (2+Z.of_N ck<=d+R*spent s s2)%Z) /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append ys) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca2)
ltac:(cbn [fst]; rewrite F2; exact Hc') Hv') as (e & ck & t2 & price & bound & remaining & Hp).
cbn [fst] in Hp. cbn [snd] in bound. rewrite F2 in Hp.
destruct (is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists (1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as [-> _]; discriminate|]. auto. }
destruct (charge_if_right c1 c2 P Q r e both price) as (d & D & le & more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y; specialize (more X Y); lia|]. auto. }
clear first second.
destruct (is_Skip c1) eqn:S1, (is_Skip c2) eqn:S2; cbn [andb FST fst] in Hci |- *.
- (* both Skip *)
apply is_Skip_true in S1, S2; subst c1 c2.
destruct b; rewrite evaluate_Skip in He; injection He as <- <-.
all: destruct (skip1 eq_refl) as (e1 & X1 & Y1), (skip2 eq_refl) as (e2 & X2 & Y2).
all: exists (Z.max e1 e2), 0, t1; split; [cbn; rewrite X1, X2; reflexivity|]; split; [unfold spent; lia|]; split; [intros bad; contradiction bad; reflexivity|]; rewrite append_List; exact (post_refl _ _ _ _ _ Hs).
- (* c1 = Skip *)
apply is_Skip_true in S1; subst c1.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ rewrite evaluate_Skip in He; injection He as <- <-.
destruct (skip1 eq_refl) as (e & X & Y).
destruct (charge_if_left (a:=a) Skip c2 P Q None e S2 X) as (d & D & le).
exists d, (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1). split; [exact D|]. split; [unfold spent; lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
+ destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Ecmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
- (* c2 = Skip *)
apply is_Skip_true in S2; subst c2.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Encmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
+ rewrite evaluate_Skip in He; injection He as <- <-.
destruct (skip2 eq_refl) as (e & X & Y).
destruct (charge_if_right (a:=a) c1 Skip P Q None e ltac:(rewrite S1; reflexivity) X) as (d & D & le & _).
exists d, (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1). split; [exact D|]. split; [unfold spent; lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
- (* neither is Skip *)
pose proof (@no_ret_correct a c ffi_t false c1 n l cs bs) as NR1. rewrite F1 in NR1. cbn [FST SND fst snd] in NR1.
pose proof (@no_ret_correct a c ffi_t false c2 n m1 cs bs) as NR2. rewrite F2 in NR2. cbn [FST SND fst snd] in NR2.
destruct nr1; [|destruct nr2]; cbn [FST fst] in Hci |- *;
rewrite ?append_Append, ?append_List in Hci |- *; rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
ci_split.
+ (* nr1 *) destruct b.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR1 eq_refl s); rewrite He in NR1; discriminate).
destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Encmp].
-- apply (post_lines _ _ _ _ _ (append xs) (append xs ++ Label n m2 0 :: append ys)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+ (* nr2 *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR2 eq_refl s); rewrite He in NR2; discriminate).
destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Ecmp].
-- apply (post_lines _ _ _ _ _ (append ys) (append ys ++ Label n m2 0 :: append xs)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
+ (* general *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys)) + 1) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
destruct r as [r'|].
-- exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ apply (post_lines _ _ _ _ _ (append ys) (append ys ++ LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 ::
Label n m2 0 :: append xs ++ [Label n (m2 + 1) 0])); [discriminate|exact Hp].
++ cbn [pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn [fc_post halt_view OPTION_MAP] in Hp'.
destruct Hp' as (_ & _ & _ & _ & _ & _ & Hpre & Hpc & Hs2).
cbn [pc upd_pc set_pc] in Hpc. cbn [labSem.code upd_pc set_pc] in Hpre.
match goal with
| Hj : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n (m2 + 1))) _ _ _),
Hl : loc_to_pc n (m2 + 1) _ = SOME ?E |- _ =>
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre)) as Hj';
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hl Hpre)) as Hl';
exists d, (1 + (ck + (1 + 0))), (upd_pc E t2)
end.
split; [apply price; reflexivity|]. split; [specialize (more ltac:(rewrite <- flag1, <- flag2; reflexivity) eq_refl); lia|]. split; [intros bad; contradiction bad; reflexivity|].
set (JT := LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 :: Label n m2 0 ::
append xs ++ [Label n (m2 + 1) 0]).
eapply (post_jump_sub _ _ _ _ _ _ (append ys ++ JT)).
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ eapply (post_trans _ _ _ _ _ _ _ _ (append ys) JT (append ys ++ JT)); [exact Hp| |].
** eapply (post_jump_sub _ _ _ _ _ _ [] JT).
--- eapply jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply post_refl, state_rel_with_pc, Hs2.
--- rewrite Hpc. subst JT. len_tac.
** rewrite LENGTH_FILTER_app. reflexivity.
++ subst JT. cbn [pc upd_pc set_pc]. len_tac.
Qed.


End Conditional.
End Qz2e2b.

Module Qz2e2c.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1.
Import ZArith.
Import Qz2e25.
Import Qz2e24.
Section CreditedLoop.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

(** Outcomes that start another round cost at most R, the price of its tick. *)
Lemma loop_round R B P (res:option (result a)) d : loop_rule R B=Some P ->
cont_loop res=true -> charge B res=Some d -> (d<=R)%Z.
Proof.
unfold loop_rule. intros rule more E. apply cont_loop_IMP in more.
destruct (p_next B) as [x|] eqn:X, (level (p_continue B) 0) as [y|] eqn:Y; cbn [zmax] in rule;
match type of rule with
| (if (?q<=?R)%Z then _ else _)=_ => destruct (Z.leb_spec q R); [clear rule|discriminate rule]
| _ => idtac end;
destruct more as [->| ->]; cbn [charge] in E; rewrite ?X, ?Y in E; try discriminate E;
injection E as <-; lia.
Qed.

Lemma level_tl l k : k<>0 -> level (List.tl l) (k-1)=level l k.
Proof.
intros nz. unfold level. replace (N.to_nat k) with (Datatypes.S (N.to_nat (k-1))) by lia.
destruct l; [destruct (N.to_nat (k-1)); reflexivity|reflexivity].
Qed.

(** Leaving the loop drops one level of breaks and continues. *)
Lemma loop_exit R B P (res:option (result a)) : loop_rule R B=Some P ->
cont_loop res=false -> charge P (exit_loop res)=charge B res.
Proof.
intros rule stop.
assert (E:P=mk_price (level (p_break B) 0) (p_return B) (p_raise B) (p_halt B)
(List.tl (p_break B)) (List.tl (p_continue B)))
by (unfold loop_rule in rule; cbv zeta in rule;
match type of rule with (if ?q then _ else _)=_ => destruct q end; congruence).
subst P. clear rule. destruct res as [x|]; [|discriminate stop].
destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in stop|-*; try reflexivity.
- destruct (N.eqb_spec k 0) as [->|nz]; [reflexivity|]. exact (level_tl _ _ nz).
- apply N.eqb_neq in stop. exact (level_tl _ _ stop).
Qed.

(** One round: no assumption on the sign of R is needed. *)
Lemma credited_loop R B P c1 s :
loop_rule R B=Some P -> credited R B (c1,s) ->
(forall res u, evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 ->
credited R P (Loop c1,dec_clock u)) -> credited R P (Loop c1,s).
Proof.
intros rule body_price IH. rename B into inner. fc_intro.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He. unfold STOP in He.
destruct (evaluate (c1, s)) as [res s1] eqn:E1.
cbn [call_args] in Hca.
cbn [flatten] in Hci |- *.
destruct (flatten false c1 n (l + 2) (l :: cs) ((l + 1) :: bs)) as [xs [nr1 m1]] eqn:F1.
cbn [FST fst] in Hci |- *. rewrite ?append_Append, ?append_List in Hci |- *.
rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
assert (Hci_all : True -> code_installed (pc t1) (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) (labSem.code t1)) by (intros _; exact Hci).
ci_split.
match goal with
| H1 : loc_to_pc n l _ = SOME ?P1, H2 : loc_to_pc n (l + 1) _ = SOME ?P2 |- _ =>
rename H1 into Ll; rename H2 into Ll1
end.
assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) ((l :: cs) ++ ((l + 1) :: bs) ++ [0])).
{ unfold is_true in *. rewrite EVERY_Forall in Hev |- *. cbn [app]. constructor; [rewrite Ll; reflexivity|].
apply Forall_app in Hev as [Hc Hbs]. apply Forall_app; split; [exact Hc|].
constructor; [rewrite Ll1; reflexivity|exact Hbs]. }
destruct (body_price false res s1 n (l + 2) (l :: cs) ((l + 1) :: bs) t1 E1
ltac:(intros ->; destruct (cont_loop (SOME Error)) eqn:X; [discriminate X|];
injection He as <- <-; exact (Hr eq_refl))
ltac:(intros ->; cbn [cont_loop exit_loop] in He; injection He as <- <-; exact (Ht eq_refl))
Hs Hca ltac:(cbn [fst]; rewrite F1; ci_at) Hev1) as (d & ck & t2 & paid & bound & remain & Hp). cbn [snd] in bound.

cbn [fst] in Hp. rewrite F1 in Hp. cbn [FST fst] in Hp.
match goal with
| H : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n l)) _ _ _) |- _ => rename H into Hjmp
end.
destruct (cont_loop res) eqn:Ecl.
- (* the loop continues *)
assert (J : (forall ck1, labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck + ck1) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t2 + ck1) t2)) /\
len_reg t2 = len_reg t1 /\ ptr_reg t2 = ptr_reg t1 /\ len2_reg t2 = len2_reg t1 /\
ptr2_reg t2 = ptr2_reg t1 /\ link_reg t2 = link_reg t1 /\
isPREFIX (labSem.code t1) (labSem.code t2) /\ state_rel s1 t2 /\
asm_fetch_aux (pc t2) (labSem.code t2) = SOME (LabAsm (Jump (Lab n l)) (n2w 0) [] 0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as [->| ->].
- cbn [fc_post halt_view OPTION_MAP] in Hp. destruct Hp as (A & B & C & D & E & F & G & Hpc & Hs1).
repeat (split; [assumption|]).
rewrite Hpc. exact (afa_isPREFIX _ _ _ _ (conj Hjmp G)).
- cbn [fc_post halt_view OPTION_MAP result_view] in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as (A & B & C & D & E & F & G & Hs1 & Hj). cbn [code_installed is_Label] in Hj.
repeat (split; [assumption|]). exact (proj1 Hj). }
destruct J as (Hev2 & R1 & R2 & R3 & R4 & R5 & Hpre & Hs1 & Hj).
pose proof (sr_clock _ _ Hs1) as Hc2.
destruct (clock s1 =? 0) eqn:Ec0.
+ injection He as <- <-. exfalso; exact (Ht eq_refl).
+ apply N.eqb_neq in Ec0.
specialize (IH res s1 eq_refl Ecl Ec0).
pose proof (loop_round _ _ _ _ _ rule Ecl paid) as cheap.
set (t1' := upd_pc (pc t1) (labSem.dec_clock t2)).
assert (Hs1' : state_rel (dec_clock s1) t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hs1).
assert (Ll' : loc_to_pc n l (labSem.code t2) = SOME (pc t1)) by exact (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll Hpre)).
destruct (IH false r s2 n l cs bs t1' He Hr Ht Hs1'
ltac:(cbn [fst call_args]; subst t1'; cbn [upd_pc set_pc labSem.dec_clock labSem.set_clock
ptr_reg len_reg ptr2_reg len2_reg link_reg]; rewrite R1, R2, R3, R4, R5; exact Hca)
ltac:(cbn [fst flatten]; rewrite F1; cbn [FST fst]; rewrite ?append_Append, ?append_List;
rewrite <- ?app_assoc; cbn [app]; subst t1'; cbn [pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];
exact (code_installed_isPREFIX _ _ _ _ (conj (Hci_all Logic.I) Hpre)))
ltac:(subst t1'; exact (every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev Hpre))))
as (e & ck3 & t3 & paid3 & bound3 & remain3 & Hp3).
cbn [fst flatten] in Hp3. rewrite F1 in Hp3. cbn [FST fst] in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite <- ?app_assoc in Hp3. cbn [app] in Hp3.
exists e, (ck + ck3), t3. split; [exact paid3|]. split;
[clear - cheap bound bound3 Ec0; cbn [fst snd] in bound3; unfold spent in *;
change (clock (dec_clock s1)) with (clock s1-1) in bound3;
rewrite N2Z.inj_sub in bound3 by lia; rewrite N2Z.inj_add; change (Z.of_N 1) with 1%Z in bound3; lia|]. split; [exact remain3|].
apply (post_step _ _ _ t1' _ _ _ _ (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) _ _ _); [| exact Hp3 | | | | | | |].
* intros K. rewrite Hev2. subst t1'. apply (jump_taken0 t2 n l (n2w 0) [] 0); [lia|exact Hj|exact Ll'].
* exact R1.
* exact R2.
* exact R3.
* exact R4.
* exact R5.
* exact Hpre.
* reflexivity.
- (* the loop exits *)
injection He as <- <-.
pose proof (eq_trans (loop_exit _ _ _ _ rule Ecl) paid) as due.
destruct res as [x|]; [|discriminate Ecl].
destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in Ecl, due |- *.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ destruct (k =? 0) eqn:Ek.
* apply N.eqb_eq in Ek; subst k. exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|].
cbn [fc_post halt_view OPTION_MAP result_view] in Hp |- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as (A & B & C & D & E & F & G & _ & Hw).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll1 G)) as Ll1'.
destruct (Hw _ Ll1') as [Hw1 Hw2].
post_split; try assumption. split; [|exact Hw2]. rewrite <- Hw1. len_tac.
* exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ apply N.eqb_neq in Ecl.
exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exfalso; exact (Hr eq_refl).
Qed.

(** The whole loop, from an invariant of its rounds. *)


End CreditedLoop.
End Qz2e2c.

Module Qz2e2d.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25.
Import ZArith.

(** Tail calls.  The clock tick of the call pays R Lab ticks, so the price of
    the callee's body is lowered by R.  A body that falls through, breaks or
    continues is an error of the call. *)
Lemma lower_charge {a} R F (r:option (result a)) : bad_fun_return r=false ->
charge (lower_rule R F) r=charge (tail_rule R F) r.
Proof.
assert (none : forall x,zmax None x=x) by (intros [x|]; reflexivity).
destruct r as [[]|]; intros E; try discriminate E; try reflexivity; apply none.
Qed.
Lemma tail_charge {a} R F (r:option (result a)) b : bad_fun_return r=false ->
charge F r=Some b -> charge (tail_rule R F) r=Some (-R+b)%Z.
Proof. destruct r as [[]|]; cbn; try discriminate; intros _ ->; reflexivity. Qed.

Section TailCalls.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.


Lemma spent_tick s u : clock s<>0 -> spent s u=(1+spent (dec_clock s) u)%Z.
Proof. intros nz. unfold spent. change (clock (dec_clock s)) with (clock s-1). lia. Qed.

Lemma credited_tail_post R F s res s' t1 t1' (L L':list (line a)) n cs bs n' cs' bs' :
bad_fun_return res=false -> clock s<>0 ->
(forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 0 + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')) ->
len_reg t1'=len_reg t1 -> ptr_reg t1'=ptr_reg t1 -> len2_reg t1'=len2_reg t1 ->
ptr2_reg t1'=ptr2_reg t1 -> link_reg t1'=link_reg t1 ->
isPREFIX (labSem.code t1) (labSem.code t1') ->
(exists b ck t2, charge F res=Some b /\ (Z.of_N ck<=b+R*spent (dec_clock s) s')%Z /\
(halt_view res<>None -> clock s'<=labSem.clock t2) /\ fc_post res s' t1' t2 ck L' n' cs' bs') ->
exists b ck t2, charge (tail_rule R F) res=Some b /\ (Z.of_N ck<=b+R*spent s s')%Z /\
(halt_view res<>None -> clock s'<=labSem.clock t2) /\ fc_post res s' t1 t2 ck L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre (b & ck & t2 & Ch & bound & remain & Hp).
destruct (priced_tail_post ck res s' t1 t1' 0 L L' n cs bs n' cs' bs' Hb Hstep E1 E2 E3 E4 E5 Hpre)
as (ck' & t3 & le & rest).
{ exists ck,t2. split;[lia|split;[exact remain|exact Hp]]. }
exists (-R+b)%Z,ck',t3. split;[exact (tail_charge _ _ _ _ Hb Ch)|]. split;[|exact rest].
rewrite (spent_tick _ _ nz), Z.mul_add_distr_l. lia.
Qed.

Theorem credited_Call_none R dest F s :
(forall p,find_code dest (regs s) (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (tail_rule R F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
replace (negb (bool_decide (@NONE (prog a * (N * N)) = NONE))) with false in He
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (call_jump s t1 dest (regs s) prog0 Hs ltac:(lia) (fun _ _ => eq_refl) Ef ltac:(eassumption))
as (loc & pc0 & El & Hl & Hstep).
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0' & Hcp0 & Hl0). rewrite Hl in Hl0. injection Hl0 as <-.

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
apply (credited_tail_post R F s _ _ t1 t1' _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
+ intros K. rewrite N.add_0_r. apply Hstep.
+ specialize (IH _ eq_refl Ec0). exact (IH true res s' loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl; reflexivity)).
Qed.

Theorem credited_RawCall R i F s :
(forall x y,lookup i (code s)=Some (Seq x y) -> clock s<>0 -> credited R F (y,dec_clock s)) ->
credited R (tail_rule R F) (RawCall i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (lookup i (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct prog0 as [| | | | | | p1 body | | | | | | | | | | | | | | | | | | | | | | | | | | | ];
cbn [dest_Seq] in He; try (injection He as <- <-; congruence).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0.
destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).
cbn [call_args] in Hca0. apply Bool.andb_true_iff in Hca0 as [_ Hcab].
cbn [flatten] in Hcp0.
destruct (flatten false p1 i (stack_alloc.next_lab (Seq p1 body) 2) [] []) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false body i m1 [] []) as [ys [nr2 m2]] eqn:F2.
cbn [FST fst] in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite <- ?app_assoc in Hcp0. cbn [app] in Hcp0.
apply code_installed_append_imp in Hcp0 as [_ Hcp0]. cbn [code_installed is_Label] in Hcp0.
destruct Hcp0 as [Hl1 Hcy].

set (P1 := pc0 + LENGTH (FILTER (negb ∘ is_Label) (append xs))).
set (t1' := upd_pc P1 (labSem.dec_clock t1)).
apply (credited_tail_post R F s _ _ t1 t1' _ (append ys) _ _ _ i [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
+ intros K. rewrite N.add_0_r. subst t1'.
apply (jump_taken0 _ i 1 (n2w 0) [] 0); [lia|eassumption|exact Hl1].
+ specialize (IH _ _ eq_refl Ec0). destruct (IH false res s' i m1 [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hcab
ltac:(cbn [fst]; rewrite F2; exact Hcy)
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)) as (b & ck & t2 & Ch & bound & remain & Hp).
cbn [fst] in Hp. rewrite F2 in Hp. exists b,ck,t2; auto.
Qed.

Theorem credited_JumpLower R r1 r2 i F s :
(forall p,lookup i (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (lower_rule R F) (JumpLower r1 r2 i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
destruct (FLOOKUP (regs s) r1) as [[x|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) r2) as [[y|]|] eqn:E2; try (injection He as <- <-; congruence).
pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
fl_norm Hci. ci_split.
destruct (asm.word_cmp Lower x y) eqn:Elw.
- cbn [find_code] in He. destruct (lookup i (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0.
+ injection He as <- <-. congruence.
+ apply N.eqb_neq in Ec0.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
rewrite (lower_charge R F res Eb).
apply (credited_tail_post R F s _ _ t1 t1' _ (append (FST (flatten true prog0 i (stack_alloc.next_lab prog0 2) [] []))) _ _ _ i [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
* intros K. rewrite N.add_0_r. subst t1'.
apply (jc_taken0 _ Lower r1 (Reg r2) i 0 (n2w 0) [] 0); [lia|eassumption| |exact Hl0].
cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
* specialize (IH _ eq_refl Ec0). exact (IH true res s' i (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)).
- injection He as <- <-.
exists 1%Z, (1 + 0), (upd_pc (pc t1 + 1) t1). split; [reflexivity|]. split; [unfold spent; lia|]. split; [intros bad; contradiction bad; reflexivity|]. eapply post_jump_sub.
+ eapply jc_not_taken; [eassumption|]. cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
+ apply post_refl, state_rel_with_pc, Hs.
+ cbn. lia.
Qed.
End TailCalls.
End Qz2e2d.

Module Qz2e2e.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25.

(** The price of a call bounds each way through it.  The callee is entered
    after one Lab instruction beyond the tick of the call, hence 1-R. *)
Lemma level_lmax x : forall y k,level (lmax x y) k=zmax (level x k) (level y k).
Proof.
unfold level. induction x as [|u x IH]; intros [|v y] k; cbn [lmax].
- destruct (N.to_nat k); reflexivity.
- replace (List.nth (N.to_nat k) (@nil (option Z)) None) with (@None Z) by (destruct (N.to_nat k); reflexivity).
destruct (List.nth _ (v::y) None); reflexivity.
- replace (List.nth (N.to_nat k) (@nil (option Z)) None) with (@None Z) by (destruct (N.to_nat k); reflexivity).
destruct (List.nth _ (u::x) None); reflexivity.
- destruct (N.to_nat k) as [|m] eqn:E; [reflexivity|]. cbn [List.nth].
specialize (IH y (N.of_nat m)). rewrite Nat2N.id in IH. exact IH.
Qed.
Lemma level_pshift d l k : level (List.map (zshift d) l) k=zshift d (level l k).
Proof. unfold level. exact (List.map_nth (zshift d) l None (N.to_nat k)). Qed.
Lemma charge_pmax {a} P Q (r:option (result a)) : charge (pmax P Q) r=zmax (charge P r) (charge Q r).
Proof. destruct r as [[]|]; cbn [charge pmax p_next p_return p_raise p_halt p_break p_continue]; try reflexivity; apply level_lmax. Qed.
Lemma charge_pshift {a} d P (r:option (result a)) : charge (pshift d P) r=zshift d (charge P r).
Proof. destruct r as [[]|]; cbn [charge pshift p_next p_return p_raise p_halt p_break p_continue]; try reflexivity; apply level_pshift. Qed.
Lemma zmax_left x y b : x=Some b -> exists e,zmax x y=Some e /\ (b<=e)%Z.
Proof. intros ->. destruct y as [d|]; [exists (Z.max b d)|exists b]; split; try reflexivity; lia. Qed.
Lemma zmax_right x y b : y=Some b -> exists e,zmax x y=Some e /\ (b<=e)%Z.
Proof. intros ->. destruct x as [d|]; [exists (Z.max d b)|exists b]; split; try reflexivity; lia. Qed.

Lemma call_rule_return {a} R F Q (r:option (result a)) b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge (call_rule R F Q None) r=Some e /\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold call_rule. cbv zeta. rewrite EF. cbn [zshift option_map after].
rewrite charge_pmax, charge_pshift, EQ. apply zmax_right. reflexivity.
Qed.
(** With a handler a normal end of the return code jumps over the handler. *)
Definition jump_over {a} (r:option (result a)) : Z := match r with None=>1 | Some _=>0 end.
Lemma call_rule_return_handled {a} R F Q K (r:option (result a)) b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge (call_rule R F Q (Some K)) r=Some e /\ (1-R+b+d+jump_over r<=e)%Z.
Proof.
intros EF EQ. unfold call_rule. cbv zeta. rewrite EF. cbn [zshift option_map after].
assert (EN:charge (next_plus 1 Q) r=Some (jump_over r+d)%Z).
{ destruct r as [x|]; [destruct x; cbn [charge next_plus jump_over p_return p_raise p_halt p_break p_continue] in *; rewrite ?Z.add_0_l; exact EQ|].
cbn [charge next_plus jump_over p_next] in *. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift, EN.
match goal with |- context [zmax ?u (zmax (zshift ?x (Some ?y)) ?v)] =>
destruct (zmax_left (zshift x (Some y)) v _ eq_refl) as (e & -> & big);
destruct (zmax_right u (Some e) _ eq_refl) as (e' & E' & big') end.
exists e'. split; [exact E'|lia].
Qed.
Lemma call_rule_raise_handled {a} R F Q K (r:option (result a)) b d : p_raise F=Some b -> charge K r=Some d ->
exists e,charge (call_rule R F Q (Some K)) r=Some e /\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold call_rule. cbv zeta. rewrite EF. cbn [zshift option_map after].
rewrite !charge_pmax, !charge_pshift, EQ.
match goal with |- context [zmax ?u (zmax ?v (zshift ?x (Some d)))] =>
destruct (zmax_right v (zshift x (Some d)) _ eq_refl) as (e & -> & big);
destruct (zmax_right u (Some e) _ eq_refl) as (e' & E' & big') end.
exists e'. split; [exact E'|lia].
Qed.
Lemma call_rule_raise {a} R F Q (w:word_loc a) b : p_raise F=Some b ->
exists e,charge (call_rule R F Q None) (Some (Exception w))=Some e /\ (1-R+b<=e)%Z.
Proof. intros EF. unfold call_rule. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn [charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma call_rule_halt {a} R F Q H (r:option (result a)) b : halt_view r<>None -> charge F r=Some b -> r<>Some TimeOut ->
exists e,charge (call_rule R F Q H) r=Some e /\ (1-R+b<=e)%Z.
Proof.
intros view EF T. unfold call_rule. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as [[]|]; try congruence; try (contradiction view; reflexivity);
cbn [charge p_halt] in EF|-*; rewrite EF; reflexivity.
Qed.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Lemma spent_call (s s1 u z : stackSem.state a c ffi_t) : clock s<>0 -> clock s1=clock s-1 ->
spent s z=(1+spent s1 u+spent u z)%Z.
Proof. unfold spent. lia. Qed.

(** A returning call: only the exits of the callee that reach the return code
    or the handler need a price there. *)
Theorem credited_returning_call_at ret_handler lr l1 l2 dest handler R F Q HK s :
(handler=None <-> HK=None) ->
(forall p, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p u, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (Some (Result (Loc l1 l2)),u) -> credited R Q (ret_handler,u)) ->
(forall h k1 k2 K, handler = Some (h,(k1,k2)) -> HK=Some K ->
forall p u, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (Some (Exception (Loc k1 k2)),u) -> credited R K (h,u)) ->
credited R (call_rule R F Q HK) (Call (Some (ret_handler,(lr,(l1,l2)))) dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca Hcah].
apply Bool.andb_true_iff in Hca as [Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn [fst flatten] in Hci |- *.
destruct (flatten false ret_handler n l cs bs) as [xs [nr1 m1]] eqn:F1.
assert (Hci_pre : True -> code_installed (pc t1)
([LabAsm (labLang.LocValue (link_reg t1) (Lab l1 l2)) (n2w 0) [] 0; compile_jump dest; Label l1 l2 0]
++ append xs) (labSem.code t1)).
{ intros _. destruct handler as [[p2 [k1 k2]]|].
- destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]]. cbn [FST fst] in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as [Hci _].
exact Hci.
- cbn [FST fst] in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof (Hci_pre Logic.I) as Hcp. cbn [app] in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct (clock s =? 0) eqn:Ec0.
{ injection He as <- <-. congruence. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set (s' := set_var (link_reg t1) (Loc l1 l2) s).
set (ta := inc_pc (upd_reg (link_reg t1) (Loc l1 l2) t1)).
assert (Hsa : state_rel s' ta) by (apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs).
assert (Ef' : find_code dest (regs s') (code s') = SOME prog0).
{ destruct dest as [d|rr]; [exact Ef|]. cbn [find_code] in Ef |- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct (decide (link_reg t1 = rr)) as [E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn [regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct (decide (link_reg t1 = rr)); [contradiction|exact Ef]. }
match goal with Hl : loc_to_pc l1 l2 (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
destruct (call_jump s' ta dest (regs s') prog0 Hsa ltac:(subst ta; cbn; lia) (fun _ _ => eq_refl) Ef'
ltac:(subst ta; cbn [pc inc_pc set_pc upd_reg labSem.set_regs labSem.code]; eassumption))
as (loc & pc0 & El & Hl0 & Hstep).
assert (Hl0t : loc_to_pc loc 0 (labSem.code t1) = SOME pc0) by exact Hl0.
set (t1' := upd_pc pc0 (labSem.dec_clock ta)).
assert (Hpre_sim : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')).
{ intros K. rewrite (lev_locvalue _ (link_reg t1) l1 l2 (n2w 0) [] 0); [|cbn; lia|eassumption].
cbn [labSem.code labSem.set_clock]. rewrite Hll, lupd_reg_clock, linc_pc_clock.
replace (labSem.clock t1 + 1 + K - 1) with (labSem.clock ta + K) by (subst ta; cbn; lia).
exact (Hstep K). }
assert (Hs1' : state_rel (dec_clock s') t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hsa).
destruct (sr_code _ _ _ _ Hsa El) as (Hca0 & pc0' & Hcp0 & Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as <-.
destruct (evaluate (prog0, dec_clock s')) as [res sP] eqn:Ep.
assert (total:forall z,spent s z=(1+spent (dec_clock s') sP+spent sP z)%Z) by (intros z; apply spent_call; [exact Ec0|reflexivity]).
assert (HPa : res <> SOME Error -> res <> SOME TimeOut -> exists b ck t2, charge F res=Some b /\ (Z.of_N ck<=b+R*spent (dec_clock s') sP)%Z /\ (halt_view res <> None -> clock sP <= labSem.clock t2) /\ fc_post res sP t1' t2 ck
(append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) loc [] []).
{ intros Hre Hrt. specialize (callee _ eq_refl Ec0). fold s' in callee.
exact (callee true res sP loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hre Hrt Hs1'
ltac:(subst t1' ta; exact Hca0) ltac:(subst t1' ta; exact Hcp0)
ltac:(subst t1' ta; cbn; rewrite Hl0t; reflexivity)). }
assert (T : len_reg t1' = len_reg t1 /\ ptr_reg t1' = ptr_reg t1 /\ len2_reg t1' = len2_reg t1 /\
ptr2_reg t1' = ptr2_reg t1 /\ link_reg t1' = link_reg t1 /\ labSem.code t1' = labSem.code t1)
by (subst t1' ta; repeat split).
destruct T as (T1 & T2 & T3 & T4 & T5 & T6).
(* the facts about the handler part of the code *)
assert (Hhd : forall p2 k1 k2 ys nr2 m2, handler = SOME (p2, (k1, k2)) ->
flatten false p2 n m1 cs bs = (ys, (nr2, m2)) ->
asm_fetch_aux (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (labSem.code t1) =
SOME (LabAsm (Jump (Lab n m2)) (n2w 0) [] 0) /\
loc_to_pc k1 k2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1) /\
code_installed (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 -> F2. clear -HciAll F2. rewrite F2 in HciAll. cbn [FST fst] in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite <- ?app_assoc in HciAll. cbn [app] in HciAll.
ci_split. repeat split; assumption. }
change (evaluate (prog0, dec_clock (set_var (link_reg t1) (Loc l1 l2) s))) with (evaluate (prog0, dec_clock s')) in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as [x|]; [|injection He as <- <-; congruence].
destruct x as [w|w|k|k|w| |f|].
- (* Result *)
destruct (negb (bool_decide (w = Loc l1 l2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP). cbn [charge] in chargeP.
cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hll HpreP)) as HllP.
destruct (HwP _ HllP) as [HpcP HsP].
assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
{ intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
rewrite Hpre_sim, N.add_assoc. apply HevP. }
specialize (normal _ _ eq_refl Ec0 Ep).
destruct (normal false r s2 n l cs bs tP He Hr Ht HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcar)
ltac:(cbn [fst]; rewrite F1; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (bR & ckR & tR & chargeR & boundR & remainR & HpR).
cbn [fst] in HpR. rewrite F1 in HpR. cbn [FST fst] in HpR.
cbn [snd] in boundR. rewrite total.
destruct handler as [[p2 [k1 k2]]|].
+ destruct HK as [K|]; [|discriminate (proj2 same eq_refl)].
destruct (call_rule_return_handled R F Q K r bP bR chargeP chargeR) as (e & chargeE & big).
destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
cbn [FST fst]. rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
set (TAIL := LabAsm (Jump (Lab n m2)) (n2w 0) [] 0 :: Label k1 k2 0 :: append ys ++ [Label n m2 0]).
destruct r as [r'|].
* exists e, ((1 + ckP) + ckR), tR. split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [exact remainR|].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- apply (post_lines _ _ _ _ _ (append xs)); [discriminate|exact HpR].
-- rewrite <- HpcP. subst TAIL. len_tac.
* pose proof HpR as HpR'. cbn [fc_post halt_view OPTION_MAP] in HpR'.
destruct HpR' as (_ & _ & _ & _ & _ & _ & HpreR & HpcR & HsR).
pose proof (isPREFIX_trans' _ _ _ HpreP HpreR) as Hpre1R.
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre1R)) as Hj'.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlm Hpre1R)) as Hlm'.
exists e, ((1 + ckP) + (ckR + (1 + 0))),
(upd_pc (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys))) tR). split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [intros bad; contradiction bad; reflexivity|].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- eapply (post_trans _ _ _ _ _ _ _ _ (append xs) TAIL (append xs ++ TAIL)); [exact HpR| |].
++ eapply (post_jump_sub _ _ _ _ _ _ [] TAIL).
** eapply jump_taken; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
** apply post_refl, state_rel_with_pc, HsR.
** rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++ rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite <- HpcP. len_tac.
+ destruct HK as [K|]; [discriminate (proj1 same eq_refl)|].
destruct (call_rule_return R F Q r bP bR chargeP chargeR) as (e & chargeE & big).
exists e, ((1 + ckP) + ckR), tR. split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [exact remainR|]. cbn [FST fst]. rewrite ?append_Append, ?append_List. cbn [app].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs) _ _ _ HsimP HpR); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
- (* Exception *)
destruct handler as [[p2 [k1 k2]]|].
+ destruct (negb (bool_decide (w = Loc k1 k2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP). cbn [charge] in chargeP.
cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlk HpreP)) as HlkP.
destruct (HwP _ HlkP) as [HpcP HsP].
assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
{ intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
rewrite Hpre_sim, N.add_assoc. apply HevP. }
cbn [call_args] in Hcah.
destruct HK as [K|]; [|discriminate (proj2 same eq_refl)].
specialize (exceptional p2 k1 k2 K eq_refl eq_refl _ _ eq_refl Ec0 Ep).
destruct (exceptional false r s2 n m1 cs bs tP He Hr Ht HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcah)
ltac:(cbn [fst]; rewrite F2; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (bH & ckH & tH & chargeH & boundH & remainH & HpH).
cbn [fst] in HpH. rewrite F2 in HpH. cbn [FST fst] in HpH.
cbn [snd] in boundH. rewrite total.
destruct (call_rule_raise_handled R F Q K r bP bH chargeP chargeH) as (e & chargeE & big).
exists e, ((1 + ckP) + ckH), tH. split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [exact remainH|]. cbn [FST fst].
rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append ys) _ _ _ HsimP HpH); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
+ injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP).
destruct HK as [K|]; [discriminate (proj1 same eq_refl)|]. destruct (call_rule_raise R F Q w bP chargeP) as (e & chargeE & big).
destruct (priced_tail_post ckP (Some (Exception w)) sP t1 t1' 1 (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest None) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL)
(ex_intro _ ckP (ex_intro _ tP (conj (N.le_refl ckP) (conj remainP HpP))))) as (ck & t2 & le & remain & post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total; unfold spent in *; lia|]. split; [exact remain|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
- injection He as <- <-; congruence.
- injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP).
destruct (call_rule_halt R F Q HK (Some (stackSem.Halt w)) bP ltac:(discriminate) chargeP ltac:(discriminate)) as (e & chargeE & big).
destruct (priced_tail_post ckP (Some (stackSem.Halt w)) sP t1 t1' 1 (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest handler) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL)
(ex_intro _ ckP (ex_intro _ tP (conj (N.le_refl ckP) (conj remainP HpP))))) as (ck & t2 & le & remain & post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total; unfold spent in *; lia|]. split; [exact remain|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
- injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP).
destruct (call_rule_halt R F Q HK (Some (FinalFFI f)) bP ltac:(discriminate) chargeP ltac:(discriminate)) as (e & chargeE & big).
destruct (priced_tail_post ckP (Some (FinalFFI f)) sP t1 t1' 1 (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest handler) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL)
(ex_intro _ ckP (ex_intro _ tP (conj (N.le_refl ckP) (conj remainP HpP))))) as (ck & t2 & le & remain & post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total; unfold spent in *; lia|]. split; [exact remain|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
Qed.




(** The form that the soundness induction asks for. *)
Theorem credited_call_step R q lr l1 l2 dest h F Q HK s :
(forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R Q (q,u)) ->
match h,HK with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R K (k,u)
| _,_=>False end ->
credited R (call_rule R F Q HK) (Call (Some(q,(lr,(l1,l2)))) dest h,s).
Proof.
intros callee normal exceptional. apply credited_returning_call_at.
- destruct h as [(k & k1 & k2)|], HK as [K|]; try contradiction exceptional; split; congruence.
- exact callee.
- intros p u E C0 V. exact (normal p _ u E C0 V).
- intros k k1 k2 K -> -> p u E C0 V. exact (exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End Qz2e2e.

Module Qz2e2f.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5.
Import Qz2e29 Qz2e2a Qz2e2b Qz2e2c Qz2e2d Qz2e2e.
Import Qz2e25 Qz2e24.

Lemma zle_refl x : zle x x.
Proof. destruct x; cbn; [lia|exact Logic.I]. Qed.
Lemma zle_trans x y z : zle x y -> zle y z -> zle x z.
Proof. destruct x,y,z; cbn; try tauto; lia. Qed.
Lemma ple_refl P : ple P P.
Proof. repeat split; intros; apply zle_refl. Qed.
Lemma ple_trans P Q S1 : ple P Q -> ple Q S1 -> ple P S1.
Proof.
intros (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6).
repeat split; intros; eapply zle_trans; eauto.
Qed.
Lemma bind_some {A B} (x:option A) (f:A->option B) y : bind x f=Some y -> exists v,x=Some v /\ f v=Some y.
Proof. destruct x as [v|]; cbn; intro H; [exists v; auto|discriminate H]. Qed.

Section CoveredState.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t).
Variables (R:Z) (T:table).

(** Installed code and the empty compile oracle survive a run. *)
Lemma credited_state_step p s r u : evaluate(p,s)=(r,u) -> credited_state R T s -> credited_state R T u.
Proof.
intros E [C O]. destruct (evaluate_code_bitmaps p s r u E) as (k & Eo & Ec & _).
split.
- intros n q L; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (C n q L)|].
apply in_map_iff in M as (x & <- & M); apply In_GENLIST_iff in M as (i & bound & ->).
cbn in L; rewrite O in L; discriminate.
- intro i; rewrite Eo; unfold shift_seq; apply O.
Qed.
(** The body found at a label or through a register is within the price of the target. *)
Lemma whole_covered s i p F : credited_state R T s -> lookup i (code s)=Some p -> whole T i=Some F ->
exists C,cost R T p=Some C /\ ple C F.
Proof.
intros [K _] L W. destruct (K i p L) as [(C & P & E & W' & le & _) _].
rewrite W in W'; injection W' as <-. exists C; auto.
Qed.
Lemma any_covered s i p F : credited_state R T s -> lookup i (code s)=Some p -> any T=Some F ->
exists C,cost R T p=Some C /\ ple C F.
Proof.
intros [K _] L W. destruct (K i p L) as [(C & P & E & W' & le & up) _].
exists C; split;[exact E|exact (ple_trans _ _ _ le (up F W))].
Qed.
Lemma raw_covered s i x y F : credited_state R T s -> lookup i (code s)=Some (Seq x y) -> raw T i=Some F ->
exists C,cost R T y=Some C /\ ple C F.
Proof. intros [K _] L W. exact (proj2 (K i _ L) x y F eq_refl W). Qed.
Lemma target_covered s (regs:fmap N (word_loc a)) (dest:(N+N)%type) p F : credited_state R T s ->
find_code dest regs (code s)=Some p -> target T dest=Some F -> exists C,cost R T p=Some C /\ ple C F.
Proof.
intros K. destruct dest as [i|reg]; cbn [find_code target]; [apply whole_covered; exact K|].
destruct (FLOOKUP regs reg) as [[|loc k]|]; try discriminate.
destruct (k=?0); [apply any_covered; exact K|discriminate].
Qed.
End CoveredState.

Section Induction.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t).
Variables (R:Z) (T:table).
Hypothesis pos : (0<=R)%Z.

Definition compound (p:prog a) : bool := match p with
| Seq _ _ | If _ _ _ _ _ | Loop _ | Call _ _ _ | RawCall _ | JumpLower _ _ _=>true | _=>false end.

Hypothesis leaf : forall p s P, compound p=false -> cost R T p=Some P -> credited R P (p,s).
Hypothesis seq : forall c1 c2 P Q s, credited R P (c1,s) ->
(forall u,evaluate(c1,s)=(None,u) -> credited R Q (c2,u)) -> credited R (pthen P Q) (Seq c1 c2,s).
Hypothesis cond : forall cmp r1 ri c1 c2 P Q s, credited R P (c1,s) -> credited R Q (c2,s) ->
credited R (if_rule c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop : forall c1 B P s, loop_rule R B=Some P -> credited R B (c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 -> credited R P (Loop c1,dec_clock u)) ->
credited R P (Loop c1,s).
Hypothesis tail : forall dest F s,
(forall p,find_code dest (regs s) (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (tail_rule R F) (Call None dest None,s).
Hypothesis rawc : forall dest F s,
(forall x y,lookup dest (code s)=Some (Seq x y) -> clock s<>0 -> credited R F (y,dec_clock s)) ->
credited R (tail_rule R F) (RawCall dest,s).
Hypothesis lower : forall r1 r2 dest F s,
(forall p,lookup dest (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (lower_rule R F) (JumpLower r1 r2 dest,s).
Hypothesis call : forall q lr l1 l2 dest h F Q H s,
(forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R Q (q,u)) ->
match h,H with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R K (k,u)
| _,_=>False end ->
credited R (call_rule R F Q H) (Call (Some(q,(lr,(l1,l2)))) dest h,s).

Theorem cost_sound_from : forall (x:prog a*stackSem.state a c ffi_t) C,
cost R T (fst x)=Some C -> credited_state R T (snd x) -> credited R C x.
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros C E K; cbn [fst snd] in *.
assert (short : forall (q:prog a) (u:stackSem.state a c ffi_t) D, clock u <= clock s -> (psize q < psize p)%nat ->
cost R T q=Some D -> credited_state R T u -> credited R D (q,u)).
{ intros q u D le S. apply (IH (q,u)). destruct (N.eq_dec (clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert (early : forall (q:prog a) (u:stackSem.state a c ffi_t) D F, clock u < clock s ->
cost R T q=Some D -> ple D F -> credited_state R T u -> credited R F (q,u)).
{ intros q u D F lt D' le U. apply (credited_mono R D F); [exact le|]. apply (IH (q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p; try (apply leaf; [reflexivity|exact E]).
all: cbn [cost] in E.
- match type of E with context [target T ?d]=>set (dest:=d) in * end.
destruct o as [[q [lr [l1 l2]]]|].
+ apply bind_some in E as (F & EF & E). apply bind_some in E as (Q & EQ & E).
assert (after_call : forall (p:prog a) res (u:stackSem.state a c ffi_t) (q':prog a) D, cost R T q'=Some D -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R D (q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply credited_state_step;[exact Ev|exact K]].
pose proof (evaluate_clock _ _ _ _ Ev) as le; cbn [set_var set_regs dec_clock set_clock clock] in le; lia. }
assert (body : forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))).
{ intros p L nz. destruct (target_covered _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early; [cbn [set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as [[h [k1 k2]]|].
* apply bind_some in E as (H & EH & E). injection E as <-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
* injection E as <-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+ destruct o0; [discriminate E|]. apply bind_some in E as (F & EF & E). injection E as <-. apply tail.
intros p L nz. destruct (target_covered _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as (P & EP & E). apply bind_some in E as (Q & EQ & E). injection E as <-. apply seq.
+ eapply short; [lia|cbn;lia|exact EP|exact K].
+ intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply credited_state_step;eassumption].
- apply bind_some in E as (P & EP & E). apply bind_some in E as (Q & EQ & E). injection E as <-. apply cond;
eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as (B & EB & E). apply (loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof (evaluate_clock _ _ _ _ Ev);cbn [dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change (credited_state R T u); eapply credited_state_step;eassumption.
- apply bind_some in E as (F & EF & E). injection E as <-. apply lower.
intros p L nz. destruct (whole_covered _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as (F & EF & E). injection E as <-. apply rawc.
intros x y L nz. destruct (raw_covered _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End Induction.

(** A priced program obeys its price at every outcome, for any code whose table is checked. *)
Theorem cost_sound {a c ffi_t} R T : (0<=R)%Z -> forall (x:prog a*stackSem.state a c ffi_t) C,
cost R T (fst x)=Some C -> credited_state R T (snd x) -> credited R C x.
Proof.
intro pos. apply cost_sound_from.
- intros p s P N E. apply (credited_leaf R T); [exact pos| |exact E].
destruct p; try reflexivity; try discriminate N; discriminate E.
- intros; apply credited_seq; assumption.
- intros; apply credited_if; assumption.
- intros c1 B P s; apply credited_loop.
- intros; apply credited_Call_none; assumption.
- intros; apply credited_RawCall; assumption.
- intros; apply credited_JumpLower; assumption.
- intros; apply credited_call_step; assumption.
Qed.
End Qz2e2f.

Module Qz2e30.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e2f.
Import ZArith.

(** The whole run enters [start] by a tail call.  It halts there, or it
    returns to [stub], which halts.  B covers what the clock does not pay.
    The first clock tick pays 1+R. *)
Definition entry_ok (R:N) (T:table) (start stub B:N) : bool := match whole T start with
| None=>false
| Some P=>(match p_halt P with None=>true | Some h=>(h<=?Z.of_N B+Z.of_N R+1)%Z end &&
match p_return P with None=>true | Some b=>
match whole T stub with None=>false | Some Q=>
match p_halt Q with None=>true | Some d=>(b+d<=?Z.of_N B+Z.of_N R+1)%Z end end end)%bool end.

Section Entry.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Variable (R:N) (T:table).
Hypothesis sound : forall p s C,credited_state (Z.of_N R) T s -> cost (Z.of_N R) T p=Some C ->
credited (Z.of_N R) C (p,s).






End Entry.
End Qz2e30.

Module Qz2e31.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e2f Qz2e27 Qz2e30.
Import ZArith FMapPositive.

(** The entry condition on the literal table.  The run may return to any
    listed function that halts, so B covers all of their halt entries. *)



Lemma whole_listed d i P : whole (table_of d) i=Some P -> exists F,List.In (i,P,F) (rows d).
Proof.
unfold table_of, index_of; cbn [whole]. induction (rows d) as [|[[j Q] G] l IH]; cbn [List.fold_right].
- rewrite PositiveMap.gempty. discriminate.
- destruct (N.eq_dec i j) as [->|ne].
+ rewrite PositiveMap.gss. intros E. injection E as <-. exists G. left. reflexivity.
+ rewrite PositiveMap.gso by (intros E; apply ne; apply (f_equal N.pos) in E; rewrite !N.succ_pos_spec in E; lia).
intros E. destruct (IH E) as [F M]. exists F. right. exact M.
Qed.



Section EntryAll.
Context {a : N} {c ffi_t : Type}.
Variable (R:N) (d:table_data).

Lemma sound p (s:stackSem.state a c ffi_t) C : credited_state (Z.of_N R) (table_of d) s ->
cost (Z.of_N R) (table_of d) p=Some C -> credited (Z.of_N R) C (p,s).
Proof. intros K E. exact (cost_sound (Z.of_N R) (table_of d) (N2Z.is_nonneg R) (p,s) C E K). Qed.



(** What a guest instance uses: two computations on the literal table. *)


End EntryAll.

(** The condition computes; the base below is the least one for R=5. *)
End Qz2e31.

Module Qz2e32.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.

Import Qz20a.

Import Qz22a.


Import Qz2e27 Qz2e31 Qz2e23.
Import ZArith.
Local Opaque StackNames.renamed.

(** The entry of the guest for any table of signatures that passes the two
    computations.  Both are facts about literals: prove them as standalone
    lemmas with the vm cast and pass the names. *)



(** The guest: 1845 Lab instructions for each Stack clock tick, none more. *)
End Qz2e32.

Module Qz2e33.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

(** The compiler's installed-state witness carries the same layout that
    deterministic label resolution produces on the filtered sections. *)
Import Qz1f2 Qz1f3.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qzf6.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import Qz1f4 Qz1f5 Qzf8 Qz1f6 Qze9.
Import LabPrice Qzef Qzf3 Qzf7 Qzf5 Qz1f7.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.

(** The interface of the Lab to native step: after the bootstrap the machine
    halts within B native steps. *)
Definition native_halts input ms (B:N) : Prop := exists n out ms' io,
n<=B /\ targetSem.evaluate (machineConfig baselineSubmission) (sourceFfi input) n ms=(Halt out,(ms',io)).

Lemma native_halts_mono input ms B C : B<=C -> native_halts input ms B -> native_halts input ms C.
Proof. intros L (n & out & m & io & bound & run);exists n,out,m,io;split;[lia|exact run]. Qed.

Theorem finite_of_native_halts B :
(forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms -> native_halts input ms B) ->
Certificate baselineSubmission infinity ->
Certificate (with_budget baselineSubmission (23077+B)) (finite (23077+B)).
Proof.
intros halts baseline. apply finite_of_native_budget;[exact baseline|].
intros input G out events E Cov ms Rel. destruct (halts input G out events E Cov ms Rel) as (n & o & m & io & bound & run).
pose proof (targetProps.evaluate_clock_le _ _ _ _ _ _ _ _ run ltac:(discriminate) bound) as done_.
unfold timed_out;rewrite done_;discriminate.
Qed.

(** The uniform count: every Lab tick takes at most 7 native steps. *)
End Qz2e33.

Module Qz2e34.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz1f7 Qz1f5 Qz1f4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz227 Qz205 Qz206 Qz207 Qz20a.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qz228 Qz229 Qzf9 Qzf8 Qze9 Qz22 Qz1f Qz20c Qz22d.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import Qz1de.
Import GasLimit.
Import SourceSemantics Observations.
Import Qz2e23 Qz2e33.


(** What the backend asks of the frontend: a run of the renamed Stack program
    from the installed state, with the clock it needs. *)
Definition renamed_run input ms out fuel : Prop := exists wr v,
stackSem.evaluate(stackLang.Call None (inl 0) None,stackSem.set_clock fuel (named_start input ms))=
(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ word_outcome wr out.
Definition covered_starts (P:_ -> _ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms -> P input ms out.
Definition renamed_run_budget limit : Prop :=
covered_starts (fun input ms out=>exists fuel,fuel<=limit /\ renamed_run input ms out fuel).

(** What the certificate asks of the backend: x native steps for each Stack
    clock tick and y more.  A weighted count proves this directly. *)
Definition native_rate x y : Prop := forall input ms out fuel,
target_state_rel riscvTarget bootstrapEndpoint ms -> renamed_run input ms out fuel -> native_halts input ms (x*fuel+y).

Theorem certificate_at_native_rate x y limit : native_rate x y -> renamed_run_budget limit ->
Certificate (with_budget baselineSubmission (23077+(x*limit+y))) (finite (23077+(x*limit+y))).
Proof.
intros rate runs. apply finite_of_native_halts;[|exact baseline_certificate].
intros input gas out events src covered ms R. destruct (runs input gas out events src covered ms R) as (fuel & bound & run).
apply (native_halts_mono input ms (x*fuel+y));[|exact (rate input ms out fuel R run)].
apply N.add_le_mono_r,N.mul_le_mono_l,bound.
Qed.

(** The uniform width 7 on top of any Stack to Lab rate. *)
End Qz2e34.

Module Qz2e35.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1fa.

Import Qz1fb.
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Import Qz20a Qz20b.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz20c Qz212 Qz217.



Import Qz218 Qz219.

Import stackSem.
Import Qz21a Qz21c Qz21b ExactAllocation.

Import Qz21e Qz1f1 Qz21f AllocationInit Qz221.



Import Qz222 Qz22c.


Import Qz1de.
Import Qz22d.
Import Qz2e20 Qz2e23 Qz2e32.
(** Stack clock for each unit of optimized Word fuel, as renamed_run_word of
    IRBackend states it.  When that bound changes, this line changes. *)
Definition word_factor := 5.

(** The Stack to Lab step at any rate after the frontend of IRBackend. *)
End Qz2e35.

Module Qz2e36.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz1f7 Qz1f5 Qz1f4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz227 Qz205 Qz206 Qz207 Qz20a.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qz228 Qz229 Qzf9 Qzf8 Qze9 Qz22 Qz1f Qz20c Qz22d.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import Qz1de.
Import GasLimit.
Import SourceSemantics Observations.
Import Qz2e20.

Import Qz2e23 Qz2e32 Qz2e33 Qz2e34 Qz2e35.


(** The two forms of the frontend's obligation, and the older clock form. *)
Definition word_inputs n : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
optimized_budget (compiled_word_start input ms) out events n.




(** Clock of the renamed Stack program for optimized Word fuel n. *)
Definition word_fuel f n := f*n+1.
(** The frontend with factor f. *)
Definition word_runs f : Prop := forall n, word_inputs n -> renamed_run_budget (word_fuel f n).

Theorem word_renamed_runs : word_runs word_factor.
Proof.
intros n cost input gas out events src covered ms R.
specialize (cost input gas out events src covered ms R).
set (w:=unoptimized_word_start input ms).
assert (restored:wordSem.set_code (fromAList WordPipeline.optimized) w=compiled_word_start input ms) by reflexivity.
pose proof cost as witness. destruct witness as (k & r & u & bound & E & outcome & trace).
assert (safe:wordSem.word_lang_safe_for_space (compiled_word_start input ms) bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert (goal:exists fuel wr v, fuel<=word_factor*n+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,stackSem.set_clock fuel (named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v)).
2:{ destruct goal as (fuel & wr & v & B & E1 & O & _);exists fuel;split;[exact B|exists wr,v;exact (conj E1 O)]. }
apply (renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs [] w
(named_start input ms) out events n).
- apply named_discharge.
- apply removed_memory_setup,R.
- reflexivity.
- reflexivity.
- reflexivity.
- discriminate.
- discriminate.
- discriminate.
- change (state_rel.state_rel ac CompilerConfig.regs 0 0 (wordSem.set_code (fromAList WordPipeline.optimized) w) (compiled_stack_start input ms) [] 0).
exact (eq_ind_r (fun a=>state_rel.state_rel ac CompilerConfig.regs 0 0 a (compiled_stack_start input ms) [] 0) (installed_word_stack_relation input ms R) restored).
- exact (eq_ind_r (fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location) safe restored).
- rewrite restored. exact cost.
Qed.









(** x native steps for each Stack clock tick and y more. *)
Definition native_score f x y n := 23077+(x*word_fuel f n+y).
Theorem optimized_word_certificate_native f x y n : word_runs f -> native_rate x y -> word_inputs n ->
Certificate (with_budget baselineSubmission (native_score f x y n)) (finite (native_score f x y n)).
Proof. intros front rate cost. exact (certificate_at_native_rate x y (word_fuel f n) rate (front n cost)). Qed.

(** a Lab ticks for each Stack clock tick and b more, 7 native steps each. *)







(** The guest, a=1845 and b=0. *)
End Qz2e36.

Module Qz2e37.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz1e0 Qz1e1 Qz2e24.

(** Weighted counting of Lab runs.  [cost] prices one executed instruction by
    its text; labels are free.  Native steps are bounded by [lab_weight]
    whenever [cost] covers the resolved layout (IRBackWeightNative). *)
Definition work (a:N) := (asm_or_cbw a + asm_with_lab a)%type.
Definition line_work {a} (l:line a) : option (work a) := match l with
| Label _ _ _ => None | Asm x _ _ => Some (inl x) | LabAsm y _ _ _ => Some (inr y) end.
Definition line_cost {a} (cost:work a->N) (l:line a) : N :=
match line_work l with Some x=>cost x | None=>0 end.

Section Weight.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types (s t u:labSem.state a c ffi_t).

(** The successor of a state, read off the body of labSem.evaluate; None when
    the run stops there (no clock, halt, error). *)
Definition lab_next s : option (labSem.state a c ffi_t) :=
if labSem.clock s =? 0 then None else
match labSem.evaluate_body (fun t=>(targetSem.TimeOut,t)) s with
| (targetSem.TimeOut,t)=>Some t | _=>None end.

Fixpoint weight_f (n:nat) s : N := match n with
| O=>0
| Datatypes.S n=>if labSem.clock s =? 0 then 0 else
match asm_fetch s with None=>0 | Some l=>
line_cost cost l+match lab_next s with Some t=>weight_f n t | None=>0 end end end.
(** Sum of the costs of the instructions executed by labSem.evaluate s; the
    instruction that halts is included. *)
Definition lab_weight s := weight_f (Datatypes.S (N.to_nat (labSem.clock s))) s.

Ltac body_cases :=
repeat match goal with
| |- context [match ?x with _ => _ end] =>
lazymatch x with context [match _ with _ => _ end] => fail | _ => idtac end;
let E := fresh "E" in destruct x eqn:E; cbn beta iota zeta end.



(** The recursive calls of evaluate are exactly the successors. *)
Lemma evaluate_next s u : lab_next s=Some u -> labSem.evaluate s=labSem.evaluate u.
Proof.
intro H. rewrite labSem.evaluate_def. change (labSem.evaluate_body labSem.evaluate s=labSem.evaluate u).
unfold lab_next in H. destruct (labSem.clock s =? 0) eqn:Z0; [discriminate H|].
unfold labSem.evaluate_body in *. rewrite Z0 in *. revert H. body_cases; intro H;
first [discriminate H|injection H as <-; reflexivity].
Qed.
Lemma lab_next_clock s u : lab_next s=Some u -> labSem.clock s<>0 /\ labSem.clock u=labSem.clock s-1.
Proof.
intro H. unfold lab_next in H. destruct (labSem.clock s =? 0) eqn:Z0; [discriminate H|].
split; [apply N.eqb_neq; exact Z0|].
unfold labSem.evaluate_body in H. rewrite Z0 in H. revert H. body_cases; intro H;
first [discriminate H|injection H as <-];
try match goal with E:share_mem_op _ _ _ _=Some(FFI_return _ _,_) |- _=>
apply share_mem_op_clock in E; cbn; rewrite E; reflexivity end;
cbn [labSem.clock inc_pc labSem.dec_clock upd_pc upd_reg set_pc labSem.set_clock labSem.set_regs
labSem.set_code_buffer]; rewrite ?asm_inst_clock; reflexivity.
Qed.


(** Without successor the result does not depend on a longer run. *)



Lemma weight_f_fuel : forall n m s, (N.to_nat (labSem.clock s)<n)%nat -> (N.to_nat (labSem.clock s)<m)%nat ->
weight_f n s=weight_f m s.
Proof.
induction n as [|n IH]; intros m s A B; [lia|]. destruct m as [|m]; [lia|]. cbn [weight_f].
destruct (labSem.clock s =? 0); [reflexivity|]. destruct (asm_fetch s) as [l|]; [|reflexivity].
destruct (lab_next s) as [t|] eqn:E; [|reflexivity].
apply lab_next_clock in E as [nz C]. rewrite (IH m t); [reflexivity|lia|lia].
Qed.
Lemma lab_weight_eqn s : lab_weight s=if labSem.clock s =? 0 then 0 else match asm_fetch s with None=>0 | Some l=>
line_cost cost l+match lab_next s with Some t=>lab_weight t | None=>0 end end.
Proof.
unfold lab_weight at 1. cbn [weight_f]. destruct (labSem.clock s =? 0); [reflexivity|].
destruct (asm_fetch s) as [l|]; [|reflexivity]. destruct (lab_next s) as [t|] eqn:E; [|reflexivity].
apply lab_next_clock in E as [nz C]. unfold lab_weight. f_equal. apply weight_f_fuel; lia.
Qed.
Lemma lab_weight_next s u l : asm_fetch s=Some l -> lab_next s=Some u ->
lab_weight s=line_cost cost l+lab_weight u.
Proof.
intros F N0. rewrite lab_weight_eqn, F, N0. destruct (lab_next_clock _ _ N0) as [nz _].
rewrite (proj2 (N.eqb_neq _ _) nz). reflexivity.
Qed.
Lemma lab_weight_last s l : asm_fetch s=Some l -> lab_next s=None -> lab_weight s<=line_cost cost l.
Proof. intros F N0. rewrite lab_weight_eqn, F, N0. destruct (labSem.clock s =? 0); lia. Qed.

(** ** Segments *)

(** From t1 the run reaches t2, whatever clock is left, and the instructions
    in between cost at most W. *)
Definition paid t1 t2 (W:N) : Prop := exists ck, forall K,
labSem.evaluate (labSem.set_clock (labSem.clock t1+ck+K) t1)=
labSem.evaluate (labSem.set_clock (labSem.clock t2+K) t2) /\
lab_weight (labSem.set_clock (labSem.clock t1+ck+K) t1)<=
W+lab_weight (labSem.set_clock (labSem.clock t2+K) t2).
(** From t1 the run stops with (res,t2) and costs at most W. *)
Definition halted t1 res t2 (W:N) : Prop := exists ck,
labSem.evaluate (labSem.set_clock (labSem.clock t1+ck) t1)=(res,t2) /\
lab_weight (labSem.set_clock (labSem.clock t1+ck) t1)<=W.

Lemma paid_refl t : paid t t 0.
Proof. exists 0; intro K; rewrite N.add_0_r; split; [reflexivity|lia]. Qed.
Lemma paid_trans t1 t2 t3 V W : paid t1 t2 V -> paid t2 t3 W -> paid t1 t3 (V+W).
Proof.
intros [c1 A] [c2 B]. exists (c1+c2); intro K.
destruct (A (c2+K)) as [A1 A2], (B K) as [B1 B2].
replace (labSem.clock t1+(c1+c2)+K) with (labSem.clock t1+c1+(c2+K)) by lia.
replace (labSem.clock t2+(c2+K)) with (labSem.clock t2+c2+K) in A1,A2 by lia.
split; [rewrite A1; exact B1|lia].
Qed.
Lemma paid_weaken t1 t2 V W : V<=W -> paid t1 t2 V -> paid t1 t2 W.
Proof. intros L [ck A]. exists ck; intro K; destruct (A K); split; [assumption|lia]. Qed.


Lemma halted_after t1 t2 res t3 V W : paid t1 t2 V -> halted t2 res t3 W -> halted t1 res t3 (V+W).
Proof.
intros [c1 A] (c2 & B1 & B2). exists (c1+c2). destruct (A c2) as [A1 A2].
rewrite N.add_assoc. split; [rewrite A1; exact B1|lia].
Qed.


(** ** One instruction *)

(** With any positive clock, t executes the instruction x and becomes u, one
    tick poorer.  The clock of u itself is irrelevant. *)
Definition one_step t (x:work a) u : Prop :=
(exists l,asm_fetch t=Some l /\ line_work l=Some x) /\
forall K,K<>0 -> lab_next (labSem.set_clock K t)=Some (labSem.set_clock (K-1) u).

Lemma one_step_run t x u K : one_step t x u -> K<>0 ->
labSem.evaluate (labSem.set_clock K t)=labSem.evaluate (labSem.set_clock (K-1) u) /\
lab_weight (labSem.set_clock K t)=cost x+lab_weight (labSem.set_clock (K-1) u).
Proof.
intros [(l & F & X) S] nz. specialize (S K nz). split; [exact (evaluate_next _ _ S)|].
rewrite (lab_weight_next (labSem.set_clock K t) _ l F S). unfold line_cost. rewrite X. reflexivity.
Qed.
(** The clocks inside t and u only fix which Stack clock they are related to:
    u may keep the clock of t or be one tick poorer. *)
Lemma paid_step t x u : one_step t x u -> labSem.clock t<=labSem.clock u+1 -> paid t u (cost x).
Proof.
intros S le. exists (labSem.clock u+1-labSem.clock t). intro K.
replace (labSem.clock t+(labSem.clock u+1-labSem.clock t)+K) with (labSem.clock u+K+1) by lia.
destruct (one_step_run t x u (labSem.clock u+K+1) S ltac:(lia)) as [A B].
replace (labSem.clock u+K+1-1) with (labSem.clock u+K) in A,B by lia.
split; [exact A|rewrite B; reflexivity].
Qed.
Lemma one_step_clock t x u k : one_step t x u -> one_step t x (labSem.set_clock k u).
Proof. intro S; exact S. Qed.
(** The step is paid by the clock of t (Tick, calls). *)
Lemma paid_tick t x u : one_step t x u -> labSem.clock u=labSem.clock t -> paid t (labSem.dec_clock u) (cost x).
Proof.
intros S E. apply paid_step; [exact (one_step_clock _ _ _ _ S)|].
change (labSem.clock t<=labSem.clock u-1+1). lia.
Qed.

Ltac step_tac F := intros; split; [eexists; split; [exact F|reflexivity]|];
let K := fresh "K" in let nz := fresh "nz" in intros K nz; unfold lab_next;
change (labSem.clock (labSem.set_clock K _)) with K; rewrite (proj2 (N.eqb_neq _ _) nz);
unfold labSem.evaluate_body; change (labSem.clock (labSem.set_clock K _)) with K;
rewrite (proj2 (N.eqb_neq _ _) nz), lset_clock_fetch, F.

Lemma step_inst t i b n : asm_fetch t=Some (Asm (Asmi (asm.Inst i)) b n) -> failed (asm_inst i t)=false ->
one_step t (inl (Asmi (asm.Inst i))) (inc_pc (asm_inst i t)).
Proof.
intros F ok. step_tac F. cbv zeta. rewrite asm_inst_with_clock.
change (failed (labSem.set_clock K (asm_inst i t))) with (failed (asm_inst i t)). rewrite ok. reflexivity.
Qed.
Lemma step_skip t b n : asm_fetch t=Some (Asm (Asmi (asm.Inst asm.Skip)) b n) -> failed t=false ->
one_step t (inl (Asmi (asm.Inst asm.Skip))) (inc_pc t).
Proof. exact (step_inst t asm.Skip b n). Qed.
Lemma step_jumpreg t r b n l1 l2 p : asm_fetch t=Some (Asm (Asmi (JumpReg r)) b n) ->
read_reg r t=Loc l1 l2 -> loc_to_pc l1 l2 (labSem.code t)=Some p ->
one_step t (inl (Asmi (JumpReg r))) (upd_pc p t).
Proof.
intros F R L. step_tac F. change (read_reg r (labSem.set_clock K t)) with (read_reg r t). rewrite R.
change (labSem.code (labSem.set_clock K t)) with (labSem.code t). rewrite L. reflexivity.
Qed.
Lemma step_cbw t r1 r2 b n w1 w2 cb : asm_fetch t=Some (Asm (Cbw r1 r2) b n) ->
read_reg r1 t=Word w1 -> read_reg r2 t=Word w2 -> buffer_write (labSem.code_buffer t) w1 (w2w w2)=Some cb ->
one_step t (inl (Cbw r1 r2)) (inc_pc (labSem.set_code_buffer cb t)).
Proof.
intros F R1 R2 B. step_tac F. change (read_reg r1 (labSem.set_clock K t)) with (read_reg r1 t).
change (read_reg r2 (labSem.set_clock K t)) with (read_reg r2 t). rewrite R1, R2.
change (labSem.code_buffer (labSem.set_clock K t)) with (labSem.code_buffer t). rewrite B. reflexivity.
Qed.
Lemma step_jump t l1 l2 w b n p : asm_fetch t=Some (LabAsm (Jump (Lab l1 l2)) w b n) ->
loc_to_pc l1 l2 (labSem.code t)=Some p -> one_step t (inr (Jump (Lab l1 l2))) (upd_pc p t).
Proof.
intros F L. step_tac F. cbn [get_pc_value]. change (labSem.code (labSem.set_clock K t)) with (labSem.code t).
rewrite L. reflexivity.
Qed.
Lemma step_jumpcmp_taken t cmp r ri l1 l2 w b n p :
asm_fetch t=Some (LabAsm (JumpCmp cmp r ri (Lab l1 l2)) w b n) ->
wordSem.word_cmp cmp (read_reg r t) (reg_imm ri t)=Some true -> loc_to_pc l1 l2 (labSem.code t)=Some p ->
one_step t (inr (JumpCmp cmp r ri (Lab l1 l2))) (upd_pc p t).
Proof.
intros F C L. step_tac F. change (read_reg r (labSem.set_clock K t)) with (read_reg r t).
change (reg_imm ri (labSem.set_clock K t)) with (reg_imm ri t). rewrite C.
cbn [get_pc_value]. change (labSem.code (labSem.set_clock K t)) with (labSem.code t). rewrite L. reflexivity.
Qed.
Lemma step_jumpcmp_not_taken t cmp r ri lb w b n : asm_fetch t=Some (LabAsm (JumpCmp cmp r ri lb) w b n) ->
wordSem.word_cmp cmp (read_reg r t) (reg_imm ri t)=Some false -> one_step t (inr (JumpCmp cmp r ri lb)) (inc_pc t).
Proof.
intros F C. step_tac F. change (read_reg r (labSem.set_clock K t)) with (read_reg r t).
change (reg_imm ri (labSem.set_clock K t)) with (reg_imm ri t). rewrite C. reflexivity.
Qed.
Lemma step_locvalue t r l1 l2 w b n p : asm_fetch t=Some (LabAsm (labLang.LocValue r (Lab l1 l2)) w b n) ->
loc_to_pc l1 l2 (labSem.code t)=Some p ->
one_step t (inr (labLang.LocValue r (Lab l1 l2))) (inc_pc (upd_reg r (Loc l1 l2) t)).
Proof.
intros F L. step_tac F. cbn [get_pc_value lab_to_loc]. change (labSem.code (labSem.set_clock K t)) with (labSem.code t).
rewrite L, lab_filterProof.bd_some_none. reflexivity.
Qed.
(** The state after an external call that returns, with the clock k. *)
Definition ffi_state_after t idx (ffi':ffi_state ffi_t) (bytes:list word8) (ad:word a) (p k:N) : labSem.state a c ffi_t :=
labSem.mk_state (fun r=>targetSem.get_reg_value (io_regs t 0 (ExtCall idx) r) (labSem.regs t r) Word)
(fun n=>io_fp_regs t 0 n) (write_bytearray ad bytes (mem t) (mem_domain t) (labSem.be t))
(mem_domain t) (shared_mem_domain t) p (labSem.be t) ffi' (shift_seq 1 (io_regs t)) (cc_regs t)
(shift_seq 1 (io_fp_regs t)) (cc_fp_regs t) (labSem.code t) (labSem.compile t) (labSem.compile_oracle t)
(labSem.code_buffer t) k (failed t) (ptr_reg t) (len_reg t) (ptr2_reg t) (len2_reg t) (link_reg t).
Section External.
Variables (t:labSem.state a c ffi_t) (idx:mlstring) (w:word a) (b:list word8) (n:N) (wl wp wl2 wp2:word a)
(l1 l2:N) (bytes bytes2:list word8) (p:N).
Hypothesis F : asm_fetch t=Some (LabAsm (CallFFI idx) w b n).
Hypothesis R1 : labSem.regs t (len_reg t)=Word wl.
Hypothesis R2 : labSem.regs t (ptr_reg t)=Word wp.
Hypothesis R3 : labSem.regs t (len2_reg t)=Word wl2.
Hypothesis R4 : labSem.regs t (ptr2_reg t)=Word wp2.
Hypothesis R5 : labSem.regs t (link_reg t)=Loc l1 l2.
Hypothesis B1 : read_bytearray wp (w2n wl) (mem_load_byte_aux (mem t) (mem_domain t) (labSem.be t))=Some bytes.
Hypothesis B2 : read_bytearray wp2 (w2n wl2) (mem_load_byte_aux (mem t) (mem_domain t) (labSem.be t))=Some bytes2.
Hypothesis L : loc_to_pc l1 l2 (labSem.code t)=Some p.
Lemma step_callffi ffi' new k : call_FFI (labSem.ffi t) (ExtCall idx) bytes bytes2=FFI_return ffi' new ->
one_step t (inr (CallFFI idx)) (ffi_state_after t idx ffi' new wp2 p k).
Proof.
intro C. step_tac F.
cbn [labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
Lemma halted_callffi o : call_FFI (labSem.ffi t) (ExtCall idx) bytes bytes2=FFI_final o ->
halted t (targetSem.Halt (FFI_outcome o)) (labSem.set_clock (labSem.clock t+1) t) (cost (inr (CallFFI idx))).
Proof.
intro C. exists 1. assert (nz:labSem.clock t+1<>0) by lia.
split.
- rewrite (lev_callffi (labSem.set_clock (labSem.clock t+1) t) idx w b n nz F).
cbn [labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
- apply (lab_weight_last (labSem.set_clock (labSem.clock t+1) t) _ F). unfold lab_next, labSem.evaluate_body.
change (labSem.clock (labSem.set_clock (labSem.clock t+1) t)) with (labSem.clock t+1).
rewrite (proj2 (N.eqb_neq _ _) nz), lset_clock_fetch, F.
cbn [labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
End External.
Lemma step_shm t op r ad b n f l u : asm_fetch t=Some (Asm (ShareMem op r ad) b n) ->
share_mem_op op r ad t=Some (FFI_return f l,u) ->
one_step t (inl (ShareMem op r ad)) (set_io_fp_regs (shift_seq 1 (io_fp_regs u)) (set_io_regs (shift_seq 1 (io_regs u)) u)).
Proof. intros F S. step_tac F. rewrite share_mem_op_set_clock, S. reflexivity. Qed.
Lemma halted_shm t op r ad b n o u : asm_fetch t=Some (Asm (ShareMem op r ad) b n) ->
share_mem_op op r ad t=Some (FFI_final o,u) ->
halted t (targetSem.Halt (FFI_outcome o)) (labSem.set_clock (labSem.clock t+1) t) (cost (inl (ShareMem op r ad))).
Proof.
intros F S. pose proof (share_mem_op_final _ _ _ _ _ _ S) as ->.
exists 1. assert (nz:labSem.clock t+1<>0) by lia. split.
- rewrite (lev_shm (labSem.set_clock (labSem.clock t+1) t) op r ad b n nz F), share_mem_op_set_clock, S. reflexivity.
- apply (lab_weight_last (labSem.set_clock (labSem.clock t+1) t) _ F). unfold lab_next, labSem.evaluate_body.
change (labSem.clock (labSem.set_clock (labSem.clock t+1) t)) with (labSem.clock t+1).
rewrite (proj2 (N.eqb_neq _ _) nz), lset_clock_fetch, F, share_mem_op_set_clock, S. reflexivity.
Qed.
Lemma halted_halt t w b n v : asm_fetch t=Some (LabAsm labLang.Halt w b n) ->
labSem.regs t (ptr_reg t)=Word v ->
halted t (halt_word_view (Word v)) (labSem.set_clock (labSem.clock t+1) t) (cost (inr labLang.Halt)).
Proof.
intros F R. exists 1. assert (nz:labSem.clock t+1<>0) by lia. split.
- rewrite (lev_halt (labSem.set_clock (labSem.clock t+1) t) w b n nz F). cbn [labSem.regs labSem.set_clock ptr_reg]. rewrite R.
cbn [halt_word_view]. destruct (bool_decide _); reflexivity.
- apply (lab_weight_last (labSem.set_clock (labSem.clock t+1) t) _ F). unfold lab_next, labSem.evaluate_body.
change (labSem.clock (labSem.set_clock (labSem.clock t+1) t)) with (labSem.clock t+1).
rewrite (proj2 (N.eqb_neq _ _) nz), lset_clock_fetch, F.
cbn [labSem.regs labSem.set_clock ptr_reg]. rewrite R. destruct (bool_decide _); reflexivity.
Qed.

(** Halt with a code label in the pointer register is an error. *)
Lemma halted_halt_loc t w b n l1 l2 : asm_fetch t=Some (LabAsm labLang.Halt w b n) ->
labSem.regs t (ptr_reg t)=Loc l1 l2 ->
halted t targetSem.Error (labSem.set_clock (labSem.clock t+1) t) (cost (inr labLang.Halt)).
Proof.
intros F R. exists 1. assert (nz:labSem.clock t+1<>0) by lia. split.
- rewrite (lev_halt (labSem.set_clock (labSem.clock t+1) t) w b n nz F).
cbn [labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
- apply (lab_weight_last (labSem.set_clock (labSem.clock t+1) t) _ F). unfold lab_next, labSem.evaluate_body.
change (labSem.clock (labSem.set_clock (labSem.clock t+1) t)) with (labSem.clock t+1).
rewrite (proj2 (N.eqb_neq _ _) nz), lset_clock_fetch, F.
cbn [labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
Qed.
End Weight.

(** ** The conclusion of the simulation *)
Section Conclusion.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types (s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).

(** fc_post with paid and halted in place of the clock equations; W takes the
    place of ck. *)
Definition wpost (r:option (result a)) (s2:stackSem.state a c ffi_t) t1 t2 (W:N) (lines:list (line a))
(n:N) (cs bs:list N) : Prop :=
match halt_view r with
| SOME res => halted cost t1 res t2 W /\ labSem.ffi t2=ffi s2
| NONE =>
paid cost t1 t2 W /\
len_reg t2 = len_reg t1 /\
ptr_reg t2 = ptr_reg t1 /\
len2_reg t2 = len2_reg t1 /\
ptr2_reg t2 = ptr2_reg t1 /\
link_reg t2 = link_reg t1 /\
isPREFIX (labSem.code t1) (labSem.code t2) /\
match OPTION_MAP (fun w => result_view w n cs bs) r with
| NONE =>
pc t2 = pc t1 + LENGTH (FILTER (negb ∘ is_Label) lines) /\ state_rel s2 t2
| SOME (Vloc n1 n2) =>
(forall n, IS_SOME (lookup n (code s2)) -> IS_SOME (loc_to_pc n 0 (labSem.code t2))) /\
forall w, loc_to_pc n1 n2 (labSem.code t2) = SOME w -> w = pc t2 /\ state_rel s2 t2
| SOME (Vcont n1 n2) =>
state_rel s2 t2 /\
code_installed (pc t2) [LabAsm (Jump (Lab n1 n2)) (n2w 0) [] 0] (labSem.code t2)
| SOME Vtimeout => labSem.ffi t2 = ffi s2 /\ labSem.clock t2 = 0
| _ => False
end
end.




Lemma wpost_step r s2 t1 t1' t2 V W (L L':list (line a)) n cs bs :
paid cost t1 t1' V -> wpost r s2 t1' t2 W L' n cs bs ->
len_reg t1' = len_reg t1 -> ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 ->
ptr2_reg t1' = ptr2_reg t1 -> link_reg t1' = link_reg t1 ->
isPREFIX (labSem.code t1) (labSem.code t1') ->
pc t1' + LENGTH (FILTER (negb ∘ is_Label) L') = pc t1 + LENGTH (FILTER (negb ∘ is_Label) L) ->
wpost r s2 t1 t2 (V+W) L n cs bs.
Proof.
intros Hstep Hp E1 E2 E3 E4 E5 Hpre Hpc. unfold wpost in *. destruct (halt_view r) as [res|].
- destruct Hp as [H F]. split; [exact (halted_after _ _ _ _ _ _ _ Hstep H)|exact F].
- destruct Hp as (P & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))); try congruence.
+ exact (paid_trans _ _ _ _ _ _ Hstep P).
+ exact (isPREFIX_trans' _ _ _ Hpre Hpre').
+ destruct (OPTION_MAP _ r) as [[]|]; try exact Hm. destruct Hm as [Hm1 Hm2]. split; [lia|exact Hm2].
Qed.
Lemma wpost_trans r s1 s2 t1 t2 t3 V W (L1 L2 L:list (line a)) n cs bs :
wpost NONE s1 t1 t2 V L1 n cs bs -> wpost r s2 t2 t3 W L2 n cs bs ->
LENGTH (FILTER (negb ∘ is_Label) L) =
LENGTH (FILTER (negb ∘ is_Label) L1) + LENGTH (FILTER (negb ∘ is_Label) L2) ->
wpost r s2 t1 t3 (V+W) L n cs bs.
Proof.
intros H1 H2 HL. cbn [wpost halt_view OPTION_MAP] in H1.
destruct H1 as (P & F1 & F2 & F3 & F4 & F5 & Hpre & Hpc & _).
apply (wpost_step _ _ _ t2 _ _ _ _ L2); try assumption; try congruence. lia.
Qed.
Lemma wpost_lines r s2 t1 t2 W (L L':list (line a)) n cs bs :
r <> NONE -> wpost r s2 t1 t2 W L n cs bs -> wpost r s2 t1 t2 W L' n cs bs.
Proof.
intros Hr Hp. unfold wpost in *. destruct (halt_view r); [exact Hp|].
destruct r as [r|]; [|congruence]. exact Hp.
Qed.
Lemma wpost_refl s t n cs bs : state_rel s t -> wpost NONE s t t 0 [] n cs bs.
Proof.
intros Hs. cbn [wpost halt_view OPTION_MAP].
refine (conj (paid_refl _ _) (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))); try reflexivity; try apply isPREFIX_REFL.
split; [cbn; lia|exact Hs].
Qed.
(** A jump into a part of the code. *)
Lemma wpost_jump r s2 t1 p V W t2 (L' L:list (line a)) n cs bs :
paid cost t1 (upd_pc p t1) V -> wpost r s2 (upd_pc p t1) t2 W L' n cs bs ->
p + LENGTH (FILTER (negb ∘ is_Label) L') = pc t1 + LENGTH (FILTER (negb ∘ is_Label) L) ->
wpost r s2 t1 t2 (V+W) L n cs bs.
Proof.
intros Hstep Hp Hpc. apply (wpost_step _ _ _ _ _ _ _ _ L' _ _ _ Hstep Hp); try reflexivity.
- apply isPREFIX_REFL.
- exact Hpc.
Qed.
End Conclusion.

(** credited with native costs: R is the credit of a Stack clock tick in
    native steps. *)
Definition wcredited {a c ffi_t} (cost:work a->N) (R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) : Prop :=
forall (t:bool) r s2 n l cs bs t1,
evaluate x=(r,s2) -> r<>SOME Error -> r<>SOME TimeOut -> state_rel (snd x) t1 ->
call_args (fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->
code_installed (pc t1) (append (FST (flatten t (fst x) n l cs bs))) (labSem.code t1) ->
EVERY (fun k=>IS_SOME (loc_to_pc n k (labSem.code t1))) (cs++bs++[0]) ->
exists b W t2, charge P r=Some b /\ (Z.of_N W<=b+R*spent (snd x) s2)%Z /\
wpost cost r s2 t1 t2 W (append (FST (flatten t (fst x) n l cs bs))) n cs bs.
Lemma wcredited_mono {a c F} cost R P Q (x:prog a*stackSem.state a c F) :
ple P Q -> wcredited cost R P x -> wcredited cost R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct (H t r s2 n l cs bs t1 A B C D E G I) as (b & W & t2 & X & Y & Z0).
destruct (charge_mono _ _ _ _ L X) as (d & X' & le). exists d,W,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
End Qz2e37.

Module Qz2e38.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e37.
Import ZArith.
Import Qz2e24 Qz2e25.
Local Open Scope N_scope.

(** Costs of the emitted Lab lines, by kind.  Costs do not depend on labels. *)
Record kinds (a:N) := mk_kinds {
k_inst : asm.inst a -> N; k_reg : N; k_cbw : N; k_share : memop -> N;
k_jump : N; k_cmp : N; k_loc : N; k_ffi : N; k_halt : N }.
Arguments mk_kinds {a}. Arguments k_inst {a}. Arguments k_reg {a}. Arguments k_cbw {a}.
Arguments k_share {a}. Arguments k_jump {a}. Arguments k_cmp {a}. Arguments k_loc {a}.
Arguments k_ffi {a}. Arguments k_halt {a}.

(** The cost function of the weighted Lab run.  Forms that flatten never
    emits cost 0; the native side must check them away. *)
Definition kind_cost {a} (W:kinds a) (x:work a) : N := match x with
| inl (Asmi (asm.Inst i))=>k_inst W i
| inl (Asmi (JumpReg _))=>k_reg W
| inl (Asmi _)=>0
| inl (Cbw _ _)=>k_cbw W
| inl (ShareMem op _ _)=>k_share W op
| inr (Jump _)=>k_jump W
| inr (JumpCmp _ _ _ _)=>k_cmp W
| inr (labLang.LocValue _ _)=>k_loc W
| inr (CallFFI _)=>k_ffi W
| inr labLang.Halt=>k_halt W
| inr _=>0 end.

Section WeightRules.
Context {a:N} (W:kinds a) (R:Z).
Definition ofw (n:N) := Z.of_N n.
Definition jump_cost (d:(N+N)%type) := match d with inl _=>k_jump W | inr _=>k_reg W end.

Definition if_wrule (x y:prog a) P Q :=
if (is_Skip x && is_Skip y)%bool then pmax P Q else
pmax (pshift (ofw (k_cmp W)) P) (pshift (ofw (k_cmp W))
(if (is_Skip x || is_Skip y || noret x || noret y)%bool then Q else next_plus (ofw (k_jump W)) Q)).

(** The jump back at the end of a round is charged here, not at Continue. *)
Definition loop_wrule B : option price :=
let ok := match zmax (p_next B) (level (p_continue B) 0) with
Some d=>(d+ofw (k_jump W)<=?R)%Z | None=>true end in
if ok then Some (mk_price (level (p_break B) 0) (p_return B) (p_raise B) (p_halt B)
(List.tl (p_break B)) (List.tl (p_continue B))) else None.

Definition enter_wrule j F := let E := zshift (ofw j-R) in
mk_price None (E (p_return F)) (E (p_raise F)) (E (p_halt F)) [] [].
Definition lower_wrule F := pmax (only_next (ofw (k_cmp W))) (enter_wrule (k_cmp W) F).
Definition call_wrule d F Q (H:option price) :=
let E := zshift (ofw (k_loc W+jump_cost d)-R) in
let ends := mk_price None None (match H with None=>E (p_raise F) | Some _=>None end) (E (p_halt F)) [] [] in
pmax ends (match H with
| None=>after (E (p_return F)) Q
| Some K=>pmax (after (E (p_return F)) (next_plus (ofw (k_jump W)) Q)) (after (E (p_raise F)) K) end).

Fixpoint wcost (T:table) (p:prog a) : option price := match p with
| Skip=>Some (only_next 0)
| stackLang.Inst i=>Some (only_next (ofw (k_inst W i)))
| stackLang.LocValue _ _ _=>Some (only_next (ofw (k_loc W)))
| CodeBufferWrite _ _=>Some (only_next (ofw (k_cbw W)))
| Tick=>Some (only_next (ofw (k_inst W asm.Skip)-R)%Z)
| ShMemOp op _ _=>Some (mk_price (Some (ofw (k_share W op)-R)%Z) None None (Some (ofw (k_share W op))) [] [])
| FFI _ _ _ _ _ _=>let e := ofw (k_loc W+k_ffi W) in Some (mk_price (Some e) None None (Some e) [] [])
| stackLang.Halt _=>Some (only_halt (ofw (k_halt W)))
| Return _=>Some (only_return (ofw (k_reg W)))
| Raise _=>Some (only_raise (ofw (k_reg W)))
| stackLang.Break k=>Some (only_break k (ofw (k_jump W)))
| stackLang.Continue k=>Some (only_continue k 0)
| Seq x y=>bind (wcost T x) (fun P=>bind (wcost T y) (fun Q=>Some (pthen P Q)))
| If _ _ _ x y=>bind (wcost T x) (fun P=>bind (wcost T y) (fun Q=>Some (if_wrule x y P Q)))
| Loop x=>bind (wcost T x) loop_wrule
| Call None d None=>bind (target T d) (fun F=>Some (enter_wrule (jump_cost d) F))
| Call None _ (Some _)=>None
| RawCall i=>bind (raw T i) (fun F=>Some (enter_wrule (k_jump W) F))
| JumpLower _ _ i=>bind (whole T i) (fun F=>Some (lower_wrule F))
| Call (Some(q,_)) d h=>bind (target T d) (fun F=>bind (wcost T q) (fun Q=>
match h with None=>Some (call_wrule d F Q None)
| Some(k,_)=>bind (wcost T k) (fun K=>Some (call_wrule d F Q (Some K))) end))
| _=>None end.

Definition wcovers T i (p:prog a) :=
(exists C P,wcost T p=Some C /\ whole T i=Some P /\ ple C P /\ (forall A,any T=Some A -> ple P A)) /\
(forall x y F,p=Seq x y -> raw T i=Some F -> exists C,wcost T y=Some C /\ ple C F).
Definition wcredited_state {c F} T (s:stackSem.state a c F) :=
(forall i p,lookup i (code s)=Some p -> wcovers T i p) /\
(forall n,FST(SND(compile_oracle s n))=[]).
End WeightRules.

(** With every cost 1 these are the old rules at rate R-1. *)
End Qz2e38.

Module Qz2e39.
Import Base.
Import words.
Import asm.


Import Qz2e38.
Open Scope N_scope.

(** Native instructions of each kind of Lab instruction in the resolved guest;
    IRBackLengths checks them against the layout. *)
Definition const_length (w:word 64) : N := let n := w2n w in
if (n <? 2^11) || (2^64-2^11 <=? n) then 1
else if (n <? 2^31) || (2^64-2^31 <=? n) then 2 else 6.

(** LongDiv and floating point have no encoding and do not occur. *)
Definition inst_length (i:asm.inst 64) : N := match i with
| asm.Skip => 0
| asm.Const _ w => const_length w
| asm.Arith (asm.Shift ast.Ror _ _ (asm.Imm _)) => 3
| asm.Arith (asm.Shift ast.Ror _ _ (asm.Reg _)) => 5
| asm.Arith (asm.LongMul _ _ _ _) => 2
| asm.Arith (asm.AddCarry _ _ _ _) | asm.Arith (asm.AddOverflow _ _ _ _)
| asm.Arith (asm.SubOverflow _ _ _ _) => 6
| _ => 1 end.

(** Jumps and branches are charged their long form.  A shared memory access,
    an external call and a halt take one more step in the evaluator. *)
Definition guest_kinds : kinds 64 := {|
k_inst := inst_length; k_reg := 1; k_cbw := 1; k_share := fun _ => 2;
k_jump := 2; k_cmp := 2; k_loc := 2; k_ffi := 2; k_halt := 3 |}.

(** The lengths agree with the encoder at the boundaries of each form. *)
End Qz2e39.

Module Qz2e3a.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qzef Qzf0 Qzf1 Qzf2.
Import Qzf3.

Import Qzf4 Qzf5 Qze9 Qz2e37.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.



(** Native steps of one instruction whose resolved text, with the label
    padding behind it, has w words.  A shared access is one machine step
    whatever its length; an external call and the halt add a dispatch. *)
Definition need (x:work 64) (w:N) : N := match x with
| inl (ShareMem _ _ _)=>1
| inl (Asmi (JumpReg _))=>N.max 1 w
| inr (CallFFI _) | inr labLang.Halt=>1+w
| _=>w end.
Definition installs (x:work 64) := match x with inr Install=>true | _=>false end.

(** What the cost function owes to a pair of source and resolved program. *)
Definition covers_layout (cost:work 64->N) (source target_code:labLang.prog 64) := forall pc line,
asm_fetch_aux pc source=Some line ->
exists x,line_work line=Some x /\ need x (layout_price target_code pc)<=cost x /\ installs x=false.

(** A boolean check of the resolved program alone, from the end.  The first
    component counts the bytes before the next executable line. *)
Definition check_line (cost:work 64->N) (line:labLang.line 64) (tail:N*bool) : N*bool :=
match line_work line with
| None=>(line_length line+fst tail,snd tail)
| Some x=>(0,(need x ((line_length line+fst tail)/4)<=?cost x) && negb (installs x) && snd tail)%bool end.
Definition check_layout (cost:work 64->N) (code:labLang.prog 64) : N*bool :=
fold_right (fun section tail=>match section with Section_ _ lines=>fold_right (check_line cost) tail lines end) (0,true) code.

Lemma is_label_work {b} (line:labLang.line b) : is_Label line=match line_work line with None=>true | Some _=>false end.
Proof. destruct line; reflexivity. Qed.

Lemma check_layout_sound cost code :
(forall base,pos_val 0 base code=base+fst (check_layout cost code)) /\
(snd (check_layout cost code)=true -> forall pc line,asm_fetch_aux pc code=Some line ->
exists x w,line_work line=Some x /\ need x (w/4)<=cost x /\ installs x=false /\
forall base,pos_val (pc+1) base code=pos_val pc base code+w).
Proof.
induction code as [|[k lines] rest IH].
{ split; [intro base; change (base=base+0); lia|intros _ pc line F; discriminate F]. }
induction lines as [|line lines IHlines]; [exact IH|].
destruct IHlines as [zero step].
change (check_layout cost (Section_ k (line::lines)::rest)) with
(check_line cost line (check_layout cost (Section_ k lines::rest))).
unfold check_line. pose proof (is_label_work line) as L. destruct (line_work line) as [x|] eqn:X.
- split.
+ intro base. rewrite (proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L. change (base=base+0); lia.
+ cbn [snd]. intros ok pc line' F. apply Bool.andb_true_iff in ok as [ok more].
apply Bool.andb_true_iff in ok as [le inst]. apply N.leb_le in le. apply Bool.negb_true_iff in inst.
rewrite (proj2 (proj2 asm_fetch_aux_def)),L in F. destruct (N.eqb_spec pc 0) as [->|nz].
* injection F as <-. exists x,(line_length line+fst (check_layout cost (Section_ k lines::rest))).
split; [exact X|]. split; [exact le|]. split; [exact inst|]. intro base.
rewrite !(proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
change (0+1 =? 0) with false. change (0 =? 0) with true. cbn iota. change (0+1-1) with 0. rewrite zero. lia.
* destruct (step more _ _ F) as (y & w & Y & le' & inst' & move). exists y,w.
split; [exact Y|]. split; [exact le'|]. split; [exact inst'|]. intro base.
rewrite !(proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
rewrite (proj2 (N.eqb_neq (pc+1) 0)),(proj2 (N.eqb_neq pc 0)) by lia.
replace (pc+1-1) with (pc-1+1) by lia. apply move.
- split.
+ intro base. rewrite (proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L,zero. cbn [fst]. lia.
+ cbn [snd]. intros ok pc line' F. rewrite (proj2 (proj2 asm_fetch_aux_def)),L in F.
destruct (step ok _ _ F) as (y & w & Y & le' & inst' & move). exists y,w.
split; [exact Y|]. split; [exact le'|]. split; [exact inst'|]. intro base.
rewrite !(proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L. apply move.
Qed.
Lemma similar_work (x y:labLang.line 64) : line_similar x y -> line_work x=line_work y.
Proof. destruct x,y; cbn; try contradiction; [reflexivity|intros ->; reflexivity|intros ->; reflexivity]. Qed.
Theorem check_layout_covers cost source target_code : code_similar source target_code ->
snd (check_layout cost target_code)=true -> covers_layout cost source target_code.
Proof.
intros sim ok pc line F.
pose proof (code_similar_IMP_asm_fetch_aux_line_similar pc _ _ sim) as same. rewrite F in same.
destruct same as [[bad _]|(x & y & E & Y & lines)]; [discriminate|]. injection E as <-.
destruct (proj2 (check_layout_sound cost target_code) ok _ _ Y) as (z & w & W & le & inst & move).
exists z. split; [rewrite (similar_work _ _ lines); exact W|]. split; [|exact inst].
unfold layout_price. rewrite move. replace (pos_val pc 0 target_code+w-pos_val pc 0 target_code) with w by lia. exact le.
Qed.


Definition covered_by {L} (cost:work 64->N) (l:option (labLang.prog 64*L)) : bool :=
match l with Some (layout,_)=>snd (check_layout cost layout) | None=>false end.
Lemma covered_by_layout {L} cost (l:option (labLang.prog 64*L)) layout labs : covered_by cost l=true ->
l=Some (layout,labs) -> snd (check_layout cost layout)=true.
Proof. intros C ->. exact C. Qed.

(** The condition on the guest. *)
Import Qzf6.
Local Opaque guest_layout filtered_guest.
Definition guest_covered (cost:work 64->N) : bool := covered_by cost guest_layout.
Lemma guest_covered_layout cost layout labs : guest_covered cost=true -> guest_layout=Some (layout,labs) ->
snd (check_layout cost layout)=true.
Proof. exact (covered_by_layout cost guest_layout layout labs). Qed.
End Qz2e3a.

Module Qz2e3b.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qzef Qzf0 Qzf1 Qzf2.
Import Qzf3.

Import Qzf4 Qzf5 Qze9 Qz2e37.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
Import Qz2e38 Qz2e39 Qz2e3a Qzf6.

(** The one computation of the resolved guest: every line, with the padding
    behind it, is at most as long as its kind says, and nothing is installed. *)
Theorem guest_kinds_cover : guest_covered (kind_cost guest_kinds) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Opaque guest_layout.



(** The source that is executed differs from the layout in the resolved bytes only. *)
End Qz2e3b.

Module Qz2e3c.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import Configuration ReducedEncoderCases.
Import Qzef.
Section SharedPrice.
Context {Ffi : Type}.
(** shared_price for any continuation ev in place of ev: the
    proof runs one instruction and never looks into the rest of the run. *)
Theorem shared_price_any (ev:labSem.state 64 config Ffi->targetSem.machine_result*labSem.state 64 config Ffi) p code2 labs tail res s2 (s1 : labSem.state 64 config Ffi) m r ad bytes len :
clock s1 <> 0 ->
asm_fetch s1 = SOME (Asm (ShareMem m r ad) bytes len) ->
(forall s', clock s' < clock s1 -> code s' = code s1 -> ev s' = (res,s2) ->
lab_finish tail p code2 labs s' res (ffi s2)) ->
(match share_mem_op m r ad s1 with
| SOME (FFI_final outcome, s') => (Halt (FFI_outcome outcome), s')
| SOME (FFI_return _ _, s') =>
ev (set_io_fp_regs (shift_seq 1 (io_fp_regs s'))
(set_io_regs (shift_seq 1 (io_regs s')) s'))
| NONE => (Error, s1)
end) = (res, s2) ->
res <> Error ->
lab_finish (1+tail) p code2 labs s1 res (ffi s2).
Proof.
intros Hc Hf IH Hev Hres mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_ShareMem mc_conf s1 t1 code2 labs ffis p m r ad bytes len
(conj (asm_fetch_aux_of _ _ Hf) (conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (sr_code_bytes R0)))))
as (bytes' & Hfa2 & He & Hbm & Hbm' & Hpv & Hok).
destruct (sr_mmio R0) as (i & Hi & _).
pose proof (sr_share_mem_domain_code_rel R0) as (D1 & D2 & D3 & D4).
destruct (D1 (pc s1) m r ad bytes' (LENGTH bytes') i (conj Hfa2 Hi)) as (index & Hle & Hfind & Hinfo).
destruct (get_memop_info m) as [name nb] eqn:Hgm.
destruct Hinfo as [HEL HAL].
destruct (memop_nb m name nb Hgm) as [Hnb1 Hnb2].
pose proof (sr_tsr R0) as Htsr. pose proof Htsr as (_ & Hpc1 & Hmem1 & Hregs1 & _).
rewrite (sr_pc R0) in Hpc1.
rewrite <- Hpc1 in Hfind.
pose proof (sr_share_mem_state_rel R0) as [S1 S2].
assert (Hidx : index < LENGTH mc_conf.(ffi_names)).
{ pose proof (find_index_LESS_LENGTH _ _ _ _ Hfind) as [_ H]. rewrite (sr_ffi_length R0). lia. }
destruct (S2 index i (conj Hi (conj Hidx Hle))) as [Hnh Hnc].
pose proof (find_index_EL _ _ _ _ Hfind) as Eidx. rewrite N.sub_0_r in Eidx.
rewrite Eidx in Hnh, Hnc.
assert (Hmemp : is_true (MEM (get_pc mc_conf.(target) ms1) mc_conf.(ffi_entry_pcs))).
{ destruct (MEM _ _) eqn:E; [reflexivity|]. exfalso.
pose proof (proj1 (find_index_NOT_MEM mc_conf.(ffi_entry_pcs) (get_pc mc_conf.(target) ms1) 0)) as X.
rewrite X in Hfind; [discriminate|rewrite E; discriminate]. }
destruct ad as [r0 off].
cbn [asm_ok inst_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hok _].
apply Bool.andb_true_iff in Hok as [Hokr Hokr0].
assert (Hgr : forall q, reg_ok q cfg -> get_reg mc_conf.(target) ms1 q = asmSem.regs t1 q)
by (intros q Hq; exact (reg_ok_tsr mc_conf t1 ms1 q Htsr Hq)).
assert (Hreg : forall q w0, regs s1 q = Word w0 -> asmSem.regs t1 q = w0).
{ intros q w0 E. pose proof (sr_regs R0 q) as E'. rewrite E in E'. cbn [word_loc_val] in E'.
injection E' as E'. auto. }
assert (Hbytes_ms : bytes_in_memory (get_pc mc_conf.(target) ms1)
(encode cfg (Inst (Mem m r (Addr r0 off)))) (get_byte mc_conf.(target) ms1)
mc_conf.(prog_addresses)).
{ apply enc_with_nop_thm in He as [nn Hb]. rewrite Hb in Hbm. apply bytes_in_memory_APPEND in Hbm as [Hbm _].
rewrite Hpc1, (sr_prog_addresses R0).
apply (bytes_in_memory_eq_mem t1 mc_conf ms1). split; [|exact Hbm].
intros a0 Ha0. apply Hmem1, Ha0. }
(* one machine step at the FFI entry point *)
assert (Hstep : forall K, K <> 0 ->
targetSem.evaluate mc_conf (ffi s1) K ms1 =
targetSem.evaluate_body (fun mc ffi ms => targetSem.evaluate mc ffi (K - 1) ms) mc_conf (ffi s1) ms1)
by (intros K HK; rewrite targetSem.evaluate_eqn, (proj2 (N.eqb_neq _ _) HK); reflexivity).
assert (HnotinD : get_pc mc_conf.(target) ms1 NOTIN mc_conf.(prog_addresses) DIFF set mc_conf.(ffi_entry_pcs))
by (intros [_ H2]; apply H2, IN_set, MEM_In, Hmemp).
rewrite share_mem_op_split, Hgm in Hev.
destruct name.
- (* MappedRead *)
unfold share_mem_load, labSem.addr in Hev.
destruct (regs s1 r0) as [w0|] eqn:Er0; [|injection Hev as <- _; contradiction].
set (v := (w0 + off)%w) in *.
assert (Hv : (get_reg mc_conf.(target) ms1 r0 + off)%w = v)
by (unfold v; rewrite (Hgr _ Hokr0), (Hreg _ _ Er0); reflexivity).
destruct (if w2n nb =? 0 then _ else _) eqn:Econd; [|injection Hev as <- _; contradiction].
assert (Hcond : (if decide (nb = n2w 0) then w2n v MOD (dimindex 64 DIV 8) = 0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite (D4 : mc_conf.(shared_addresses) = shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct (decide (nb = n2w 0)) as [E0|E0].
- rewrite (proj2 (bool_decide_spec _) E0) in Econd.
apply Bool.andb_true_iff in Econd as [E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split; assumption.
- rewrite (bool_decide_false _ E0) in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3, Econd. }
rewrite Hnb1 in Hev.
destruct (call_FFI (ffi s1) (SharedMem MappedRead) [nb] (word_to_bytes v false)) as [new_ffi new_bytes|outcome] eqn:Ecall.
+ (* FFI_return *)
set (s1' := set_clock (clock s1 - 1) (set_pc (pc s1 + 1)
(set_regs ((r =+ Word (word_of_bytes false (n2w 0) new_bytes)) (regs s1))
(set_ffi new_ffi s1)))) in Hev.
set (s1'' := set_io_fp_regs (shift_seq 1 (io_fp_regs s1')) (set_io_regs (shift_seq 1 (io_regs s1')) s1')) in Hev.
set (ms3 := mc_conf.(ffi_interfer) 0 (index, (new_bytes, ms1))).
set (pc' := (p + n2w (pos_val (pc s1) 0 code2 + LENGTH bytes'))%w) in *.
set (t1'' := asmSem.set_regs
(fun n => if decide (n = r) then word_of_bytes false (n2w 0) new_bytes else asmSem.regs t1 n)
(asmSem.set_pc pc' t1)).
assert (Hvalid : is_valid_mapped_read (get_pc mc_conf.(target) ms1) nb (Addr r0 off) r pc'
mc_conf.(target) ms1 mc_conf.(prog_addresses))
by exact (memop_read_valid mc_conf.(target) ms1 _ m nb _ r (Addr r0 off) pc' Hgm Hbytes_ms).
assert (Htsr3 : target_state_rel mc_conf.(target) t1'' ms3).
{ assert (Htsr0 : target_state_rel mc_conf.(target)
(asmSem.set_pc (EL index mc_conf.(ffi_entry_pcs)) t1) ms1)
by (rewrite Eidx, Hpc1, <- (sr_pc R0), set_pc_same; exact Htsr).
destruct (S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target) ms1 r0 + off)%w
(ffi s1) new_ffi i
(conj Hi (conj Hle (conj Hidx (conj (RTC_REFL _ _) (conj HAL
(conj (sr_prog_addresses R0) (conj eq_refl Htsr0))))))))
as (op & Eop & X).
rewrite HEL in Eop. injection Eop as <-.
apply X. rewrite Hv. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|].
split; [exact Hvalid|]. exact Ecall. }
destruct (IH s1'' ltac:(unfold s1'', s1'; lst_cbn; lia) eq_refl Hev
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf)
t1'' ms3 Et) as (k' & ms' & bound & E).
{ apply (oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf) new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'', s1'; lst_cbn; repeat split].
apply (next_interference_SharedMem mc_conf ms1 index MappedRead nb r0 off r pc' (ffi s1) new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact (fun E => Hnh (eq_sym E))|].
split; [exact (fun E => Hnc (eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv; intros E0; destruct (decide (nb = n2w 0)); [exact (proj1 Hcond)|contradiction]|].
split; [rewrite Hv; exact (proj2 Hcond)|].
split; [intros _; split; [exact Hvalid|rewrite HEL, Hv; exact Ecall]|]. intros E0; discriminate E0. }
{
apply (state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);
unfold s1'', s1', t1''; lst_cbn; ast_cbn; try reflexivity; try exact Htsr3.
- exists (SharedMem MappedRead), [nb], (word_to_bytes v false), new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- intros q. rewrite APPLY_UPDATE_THM. destruct (decide (r = q)) as [<-|Hne].
+ destruct (decide (r = r)); [reflexivity|congruence].
+ destruct (decide (q = r)); [congruence|]. apply (sr_regs R0). }
assert (HK : 1+k' <> 0) by lia.
exists (1+k'),ms'. split; [lia|]. rewrite (Hstep _ HK). unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn]; [|exfalso; apply Hn; split; [exact (proj1 Hcond)|split; [exact (proj2 Hcond)|exact Hvalid]]].
rewrite Ecall. unfold apply_oracle.
unfold s1'', s1' in E. lst_cbn. replace (1+k'-1) with k' by lia. exact E.
+ (* FFI_final *)
injection Hev as <- <-. exists 1,ms1. split; [lia|]. rewrite (Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn].
2:{ exfalso. apply Hn. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|].
exact (memop_read_valid mc_conf.(target) ms1 _ m nb _ r (Addr r0 off) _ Hgm Hbytes_ms). }
rewrite Ecall. reflexivity.
- (* MappedWrite *)
unfold share_mem_store, labSem.addr in Hev.
destruct (regs s1 r) as [wr|] eqn:Er; [|injection Hev as <- _; contradiction].
destruct (regs s1 r0) as [w0|] eqn:Er0; [|injection Hev as <- _; contradiction].
set (v := (w0 + off)%w) in *.
assert (Hv : (get_reg mc_conf.(target) ms1 r0 + off)%w = v)
by (unfold v; rewrite (Hgr _ Hokr0), (Hreg _ _ Er0); reflexivity).
assert (Hwr : get_reg mc_conf.(target) ms1 r = wr) by (rewrite (Hgr _ Hokr); exact (Hreg _ _ Er)).
destruct (if w2n nb =? 0 then _ else _) eqn:Econd; [|injection Hev as <- _; contradiction].
assert (Hcond : (if decide (nb = n2w 0) then w2n v MOD (dimindex 64 DIV 8) = 0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite (D4 : mc_conf.(shared_addresses) = shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct (decide (nb = n2w 0)) as [E0|E0].
- rewrite (proj2 (bool_decide_spec _) E0) in Econd.
apply Bool.andb_true_iff in Econd as [E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split; assumption.
- rewrite (bool_decide_false _ E0) in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3, Econd. }
rewrite Hnb1, (memop_store_bytes m nb wr (sr_good_dimindex R0) Hgm) in Hev.
set (wbytes := (if decide (nb = n2w 0) then word_to_bytes wr false
else word_to_bytes_aux (w2n nb) wr false) ++ word_to_bytes v false) in Hev.
assert (Hvalid : forall pc0 : word 64, is_valid_mapped_write (get_pc mc_conf.(target) ms1) nb (Addr r0 off) r pc0
mc_conf.(target) ms1 mc_conf.(prog_addresses))
by (intros pc0; exact (memop_write_valid mc_conf.(target) ms1 _ m nb _ r (Addr r0 off) pc0 Hgm Hbytes_ms)).
destruct (call_FFI (ffi s1) (SharedMem MappedWrite) [nb] wbytes) as [new_ffi new_bytes|outcome] eqn:Ecall.
+ (* FFI_return *)
set (s1' := inc_pc (dec_clock (set_ffi new_ffi s1))) in Hev.
set (s1'' := set_io_fp_regs (shift_seq 1 (io_fp_regs s1')) (set_io_regs (shift_seq 1 (io_regs s1')) s1')) in Hev.
set (ms3 := mc_conf.(ffi_interfer) 0 (index, (new_bytes, ms1))).
set (pc' := (p + n2w (pos_val (pc s1) 0 code2 + LENGTH bytes'))%w) in *.
set (t1'' := asmSem.set_pc pc' t1).
assert (Ecall' : call_FFI (ffi s1) (SharedMem MappedWrite) [nb]
((let w := get_reg mc_conf.(target) ms1 r in
if decide (nb = n2w 0) then word_to_bytes w false
else word_to_bytes_aux (w2n nb) w false) ++
word_to_bytes (get_reg mc_conf.(target) ms1 r0 + off)%w false) =
FFI_return new_ffi new_bytes)
by (cbv zeta; rewrite Hwr, Hv; exact Ecall).
assert (Htsr3 : target_state_rel mc_conf.(target) t1'' ms3).
{ assert (Htsr0 : target_state_rel mc_conf.(target)
(asmSem.set_pc (EL index mc_conf.(ffi_entry_pcs)) t1) ms1)
by (rewrite Eidx, Hpc1, <- (sr_pc R0), set_pc_same; exact Htsr).
destruct (S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target) ms1 r0 + off)%w
(ffi s1) new_ffi i
(conj Hi (conj Hle (conj Hidx (conj (RTC_REFL _ _) (conj HAL
(conj (sr_prog_addresses R0) (conj eq_refl Htsr0))))))))
as (op & Eop & X).
rewrite HEL in Eop. injection Eop as <-.
apply X. rewrite Hv. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|].
split; [exact (Hvalid pc')|]. rewrite <- Hv. exact Ecall'. }
destruct (IH s1'' ltac:(unfold s1'', s1'; lst_cbn; lia) eq_refl Hev
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf)
t1'' ms3 Et) as (k' & ms' & bound & E).
{ apply (oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf) new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'', s1'; lst_cbn; repeat split].
apply (next_interference_SharedMem mc_conf ms1 index MappedWrite nb r0 off r pc' (ffi s1) new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact (fun E => Hnh (eq_sym E))|].
split; [exact (fun E => Hnc (eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv; intros E0; destruct (decide (nb = n2w 0)); [exact (proj1 Hcond)|contradiction]|].
split; [rewrite Hv; exact (proj2 Hcond)|].
split; [intros E0; discriminate E0|].
intros _. split; [exact (Hvalid pc')|rewrite HEL; exact Ecall']. }
{
apply (state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);
unfold s1'', s1', t1''; lst_cbn; ast_cbn; try reflexivity; try exact Htsr3.
- exists (SharedMem MappedWrite), [nb], wbytes, new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- exact (sr_regs R0). }
assert (HK : 1+k' <> 0) by lia.
exists (1+k'),ms'. split; [lia|]. rewrite (Hstep _ HK). unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn];
[|exfalso; apply Hn; split; [exact (proj1 Hcond)|split; [exact (proj2 Hcond)|exact (Hvalid _)]]].
rewrite Hwr. cbv zeta in Ecall'. rewrite Hwr, Hv in Ecall'. rewrite Ecall'. unfold apply_oracle.
unfold s1'', s1' in E. lst_cbn. replace (1+k'-1) with k' by lia. exact E.
+ (* FFI_final *)
injection Hev as <- <-. exists 1,ms1. split; [lia|]. rewrite (Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn].
2:{ exfalso. apply Hn. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|exact (Hvalid _)]. }
rewrite Hwr. unfold wbytes in Ecall. rewrite Ecall. reflexivity.
Qed.


(** Only the state after this very access has to be finished. *)
Theorem shared_price_at p code2 labs tail (s1 : labSem.state 64 config Ffi) m r ad bytes len f l u res (s2 : labSem.state 64 config Ffi) :
clock s1 <> 0 -> asm_fetch s1 = SOME (Asm (ShareMem m r ad) bytes len) ->
share_mem_op m r ad s1=Some (FFI_return f l,u) -> res<>Error ->
lab_finish tail p code2 labs (set_io_fp_regs (shift_seq 1 (io_fp_regs u)) (set_io_regs (shift_seq 1 (io_regs u)) u)) res (ffi s2) ->
lab_finish (1+tail) p code2 labs s1 res (ffi s2).
Proof.
intros nz F S ok rest.
set (v:=set_io_fp_regs (shift_seq 1 (io_fp_regs u)) (set_io_regs (shift_seq 1 (io_regs u)) u)) in *.
apply (shared_price_any (fun s'=>if classical_dec (s'=v) then (res,s2) else (Error,s')) _ _ _ _ _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. destruct (classical_dec (s'=v)) as [->|_]; [exact rest|]. injection E as E _. congruence.
- rewrite S. fold v. destruct (classical_dec (v=v)) as [_|n]; [reflexivity|contradiction n; reflexivity].
- exact ok.
Qed.
Theorem shared_price_final p code2 labs (s1 : labSem.state 64 config Ffi) m r ad bytes len o u :
clock s1 <> 0 -> asm_fetch s1 = SOME (Asm (ShareMem m r ad) bytes len) ->
share_mem_op m r ad s1=Some (FFI_final o,u) ->
lab_finish 1 p code2 labs s1 (Halt (FFI_outcome o)) (ffi u).
Proof.
intros nz F S. apply (shared_price_any (fun s'=>(Error,s')) _ _ _ 0 _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. discriminate E.
- rewrite S. reflexivity.
- discriminate.
Qed.
End SharedPrice.
End Qz2e3c.

Module Qz2e3d.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qzef Qzf0 Qzf1 Qzf2.
Import Qzf3.

Import Qzf4 Qzf5 Qze9 Qz2e37 Qz2e3c Qz2e3a.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.



Ltac lab_error H R := injection H as <- _; exfalso; apply R; reflexivity.
Section Weighted.
Context {F:Type} (cost:work 64->N).
Implicit Types (s u:labSem.state 64 config F).

Lemma step_here s x u : one_step s x u -> clock s<>0 ->
labSem.evaluate s=labSem.evaluate (labSem.set_clock (clock s-1) u) /\
lab_weight cost s=cost x+lab_weight cost (labSem.set_clock (clock s-1) u).
Proof.
intros S nz. pose proof (one_step_run cost _ _ _ (clock s) S nz) as R.
replace (labSem.set_clock (clock s) s) with s in R by (destruct s; reflexivity). exact R.
Qed.
Lemma weight_stop s line x : clock s<>0 -> asm_fetch s=Some line -> line_work line=Some x -> cost x<=lab_weight cost s.
Proof.
intros nz Hf X. rewrite lab_weight_eqn,Hf,(proj2 (N.eqb_neq _ _) nz). unfold line_cost. rewrite X. lia.
Qed.

(** Native steps of a run that does not fail are at most its weight. *)
Theorem weighted_layout_bound p target_code labs source (covered:covers_layout cost source target_code) :
forall s res t,labSem.code s=source -> labSem.evaluate s=(res,t) -> res<>Error ->
lab_finish (lab_weight cost s) p target_code labs s res (ffi t).
Proof.
intros s1. remember (clock s1) as n eqn:E. revert s1 E.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s1 E res t code_ok Hev Hres.
assert (recur : forall x u v,one_step s1 x u -> v=labSem.set_clock (clock s1-1) u -> clock s1<>0 ->
labSem.code u=labSem.code s1 -> lab_edge (need x (layout_price target_code (pc s1))) p target_code labs s1 v ->
need x (layout_price target_code (pc s1))<=cost x -> lab_finish (lab_weight cost s1) p target_code labs s1 res (ffi t)).
{ intros x u v S -> nz C edge le. destruct (step_here _ _ _ S nz) as [A B]. rewrite B.
eapply finish_weaken; [apply N.add_le_mono_r; exact le|]. eapply finish_after_edge; [exact edge|].
eapply (IH (clock s1-1)); [lia|reflexivity|exact (eq_trans C code_ok)|rewrite <- A; exact Hev|exact Hres]. }
pose proof Hev as whole_run. rewrite labSem.evaluate_def in Hev.
destruct (N.eqb_spec (clock s1) 0) as [Hc0|Hc].
{ injection Hev as <- <-. intros mc a ms Et Ho R. exists 0,ms. split; [lia|].
rewrite targetSem.evaluate_eqn; reflexivity. }
destruct (asm_fetch s1) as [line|] eqn:Hf; [|lab_error Hev Hres].
assert (B:exists x,line_work line=Some x /\ need x (layout_price target_code (pc s1))<=cost x /\ installs x=false).
{ apply covered. rewrite <- code_ok. exact Hf. }
destruct B as (work_ & B & le & static).
destruct line as [k1 k2 l | b bytes len | x w bytes len]; [discriminate B|injection B as <-|injection B as <-].
- destruct b as [i|r1 r2|m r ad].
+ destruct i as [i|w0|cmp0 rr ri w0|w0|r|r w0]; try (lab_error Hev Hres).
* cbv zeta in Hev. destruct (failed (asm_inst i s1)) eqn:Efl; [lab_error Hev Hres|].
destruct (asm_inst_consts i s1) as [_ [Ccode [Cclock _]]].
eapply recur; [exact (step_inst _ _ _ _ Hf Efl)| |exact Hc|exact Ccode| |exact le].
2:{ apply (inst_price _ _ _ _ _ _ _ Hc Hf ltac:(rewrite Efl; discriminate)). }
apply state_eq_intro; try reflexivity. lst_cbn. rewrite Cclock. reflexivity.
* destruct (regs s1 r) as [w1|n1 n2] eqn:Er; [lab_error Hev Hres|].
destruct (loc_to_pc n1 n2 (labSem.code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact (step_jumpreg _ _ _ _ _ _ _ Hf Er Ex)|reflexivity|exact Hc|reflexivity| |exact le].
pose proof (jumpreg_price p target_code labs _ _ _ _ _ _ _ Hf Er Ex) as edge.
intros mc a ms Et Ho R. destruct (edge mc a ms Et Ho R) as (c1 & a1 & m1 & small & rest).
exists c1,a1,m1. split; [cbn [need]; lia|exact rest].
+ destruct (regs s1 r1) as [w1|] eqn:Er1; [|lab_error Hev Hres].
destruct (regs s1 r2) as [w2|] eqn:Er2; [|lab_error Hev Hres].
destruct (wordSem.buffer_write (code_buffer s1) w1 (w2w w2)) as [cb|] eqn:Cb; [|lab_error Hev Hres].
eapply recur; [exact (step_cbw _ _ _ _ _ _ _ _ Hf Er1 Er2 Cb)|reflexivity|exact Hc|reflexivity| |exact le].
exact (buffer_price p target_code labs _ _ _ _ _ _ _ _ Hc Hf Er1 Er2 Cb).
+ cbn [need] in le. destruct (share_mem_op m r ad s1) as [[[f l|o] u]|] eqn:Es; [| |lab_error Hev Hres].
* pose proof (step_shm _ _ _ _ _ _ _ _ _ Hf Es) as S.
destruct (lab_filterProof.share_mem_op_return_frame _ _ _ _ _ _ _ Es) as (Cc & _ & _ & _ & Ck & _).
destruct (step_here _ _ _ S Hc) as [_ W]. rewrite W.
eapply finish_weaken; [apply N.add_le_mono_r; exact le|].
apply (shared_price_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es Hres).
set (v:=set_io_fp_regs (shift_seq 1 (io_fp_regs u)) (set_io_regs (shift_seq 1 (io_regs u)) u)) in *.
replace (labSem.set_clock (clock s1-1) v) with v
by (apply state_eq_intro; try reflexivity; exact Ck).
eapply (IH (clock v)); [change (clock v) with (clock u); lia|reflexivity|exact (eq_trans Cc code_ok)|exact Hev|exact Hres].
* injection Hev as <- <-. eapply finish_weaken; [|exact (shared_price_final _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es)].
eapply N.le_trans; [exact le|]. exact (weight_stop _ _ _ Hc Hf eq_refl).
- destruct x as [[l1 l2]|cmp rr ri [l1 l2]|lab|r [l1 l2]|name| |].
+ cbn [get_pc_value] in Hev. destruct (loc_to_pc l1 l2 (labSem.code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact (step_jump _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact (price_Jump p target_code labs _ _ _ _ _ _ _ Hc Hf Ex).
+ destruct (wordSem.word_cmp cmp (regs s1 rr) (labSem.reg_imm ri s1)) as [[|]|] eqn:Ec; [| |lab_error Hev Hres].
* cbn [get_pc_value] in Hev. destruct (loc_to_pc l1 l2 (labSem.code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact (step_jumpcmp_taken _ _ _ _ _ _ _ _ _ _ Hf Ec Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact (price_JumpCmp_true p target_code labs _ _ _ _ _ _ _ _ _ _ Hc Hf Ec Ex).
* eapply recur; [exact (step_jumpcmp_not_taken _ _ _ _ _ _ _ _ Hf Ec)|reflexivity|exact Hc|reflexivity| |exact le].
exact (price_JumpCmp_false p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ec).
+ intros mc a ms Et Ho R. exfalso. exact (cc_Call _ _ _ _ _ Hf _ _ _ _ _ _ R).
+ cbn [get_pc_value lab_to_loc] in Hev. destruct (loc_to_pc l1 l2 (labSem.code s1)) as [x|] eqn:Ex.
* eapply recur; [exact (step_locvalue _ _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact (price_LocValue p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ex).
* rewrite (proj2 (bool_decide_spec (NONE = @NONE N)) eq_refl) in Hev. lab_error Hev Hres.
+ destruct (regs s1 (len_reg s1)) as [wl|] eqn:El1; [|lab_error Hev Hres].
destruct (regs s1 (ptr_reg s1)) as [wp|] eqn:Ep1; [|lab_error Hev Hres].
destruct (regs s1 (len2_reg s1)) as [wl2|] eqn:El2; [|lab_error Hev Hres].
destruct (regs s1 (ptr2_reg s1)) as [wp2|] eqn:Ep2; [|lab_error Hev Hres].
destruct (regs s1 (link_reg s1)) as [wlk|n1 n2] eqn:Elk; [lab_error Hev Hres|].
destruct (read_bytearray wp (w2n wl) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)))
as [xb|] eqn:Exb; [|lab_error Hev Hres].
destruct (read_bytearray wp2 (w2n wl2) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)))
as [xb2|] eqn:Exb2; [|lab_error Hev Hres].
destruct (loc_to_pc n1 n2 (labSem.code s1)) as [new_pc|] eqn:Enp; [|lab_error Hev Hres].
cbn [need] in le. rewrite N.add_comm in le.
destruct (call_FFI (ffi s1) (ExtCall name) xb xb2) as [io bs|outcome] eqn:Ecall.
* destruct (step_here _ _ _ (step_callffi _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp _ _ (clock s1-1) Ecall) Hc) as [A W].
rewrite W. eapply finish_weaken; [apply N.add_le_mono_r; exact le|].
apply (external_price _ _ _ _ res (ffi t) _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp).
rewrite Ecall. cbv zeta.
eapply (IH (clock s1-1)); [lia|reflexivity|exact code_ok|exact Hev|exact Hres].
* injection Hev as <- <-. eapply finish_weaken; [eapply N.le_trans; [|exact (weight_stop _ _ _ Hc Hf eq_refl)]; exact le|].
eapply finish_weaken; [|apply (external_price _ _ _ 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp)];
[lia|rewrite Ecall; auto].
+ discriminate static.
+ destruct (regs s1 (ptr_reg s1)) as [v|] eqn:Ev; [|lab_error Hev Hres].
pose proof (halt_price p target_code labs s1 _ _ _ _ Hf Ev) as endprice.
destruct (bool_decide (v = n2w 0)) eqn:zero; injection Hev as <- <-;
(eapply finish_weaken; [|exact endprice]; eapply N.le_trans; [exact le|exact (weight_stop _ _ _ Hc Hf eq_refl)]).
Qed.
End Weighted.




(** A checked cost function turns the weight of each halting run of the
    resolved guest into the certified native budget. *)
End Qz2e3d.

Module Qz2e3e.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import labLang lab_filter.


Import labSem labProps.
Import wordLang (word_loc, Word, Loc).
Import targetSem (machine_result(..)).
Open Scope N_scope.

Import lab_filterProof.
Import Qz2e37.

(** The weight of a Lab run through the two maps before the target proof:
    aligned memory domains, and the removal of the Skip lines. *)
Section Transfer.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types (s t u:state a c ffi_t).

Ltac st_cbn :=
cbn [regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs
cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg
ptr2_reg len2_reg link_reg
set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be
set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile
set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg
set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert shift_seq fst snd
filter_skip] in *.

Ltac split_hyp H :=
match type of H with
| context [match ?x with _ => _ end] =>
lazymatch x with
| context [match _ with _ => _ end] => fail
| filter_skip ?v => is_var v; destruct v as [|[? ?] ?]
| context [option_map _ ?y] => let E := fresh "E" in destruct y eqn:E
| _ => let E := fresh "E" in destruct x eqn:E
end
end.

Ltac norm_H H :=
cbn beta iota zeta in H; st_cbn;
rewrite ?asm_inst_set_compile, ?asm_inst_set_compile_oracle, ?asm_inst_set_pc,
?asm_inst_set_code, ?share_mem_op_set_compile, ?share_mem_op_set_compile_oracle,
?share_mem_op_set_pc, ?share_mem_op_set_code, ?loc_to_pc_filter in H;
rewrite ?option_map_SOME, ?option_map_NONE in H; rewrite ?bd_some_none, ?bd_none_none in H;
cbn beta iota zeta in H; st_cbn.

Ltac rw_eqs :=
repeat (match goal with
| E : ?x = _ |- context [?x] => progress rewrite E
end; cbn beta iota zeta; st_cbn).

Ltac norm_goal :=
cbn beta iota zeta; st_cbn;
rewrite ?asm_inst_with_clock, ?asm_inst_set_pc, ?share_mem_op_set_clock, ?share_mem_op_set_pc;
cbn beta iota zeta; st_cbn.

Ltac frames :=
rewrite ?asm_inst_code, ?asm_inst_compile, ?asm_inst_compile_oracle, ?asm_inst_pc,
?asm_inst_clock in *;
repeat match goal with
| E : share_mem_op _ _ _ _ = SOME (FFI_return _ _, ?s') |- _ =>
lazymatch goal with
| _ : code s' = _ |- _ => fail
| _ => destruct (share_mem_op_return_frame _ _ _ _ _ _ _ E) as (? & ? & ? & ? & ? & ?)
end
end;
repeat match goal with
| F : ?p ?v = _ |- context [?p ?v] =>
is_var v;
lazymatch p with
| code => idtac | compile => idtac | compile_oracle => idtac
| pc => idtac | clock => idtac | failed => idtac
end;
progress rewrite F
end.

Ltac field_tac S :=
first [ reflexivity | assumption | lia
| apply adjust_pc_all_skips; exact S
| eapply loc_to_pc_adjust_pc_append; eassumption
| rewrite filter_skip_append; reflexivity
| apply functional_extensionality; intros; reflexivity ].

Ltac al_cbn :=
cbn [regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs
cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg
ptr2_reg len2_reg link_reg
set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be
set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile
set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg
set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert
align_dm align_sdm] in *.

Ltac split_goal :=
match goal with
| |- context [match ?x with _ => _ end] =>
lazymatch x with
| context [match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E
end
end.

(** ** Maps of states that commute with every step *)
Section Mapped.
Variable f : state a c ffi_t->state a c ffi_t.
Hypothesis keeps_clock : forall s,clock (f s)=clock s.
Hypothesis keeps_fetch : forall s,asm_fetch (f s)=asm_fetch s.
Hypothesis keeps_next : forall s,lab_next (f s)=option_map f (lab_next s).
Lemma lab_weight_map s : lab_weight cost (f s)=lab_weight cost s.
Proof.
remember (clock s) as n eqn:E. revert s E. induction n as [n IH] using (well_founded_induction N.lt_wf_0). intros s E.
rewrite (lab_weight_eqn cost (f s)),(lab_weight_eqn cost s),keeps_clock,keeps_fetch,keeps_next.
destruct (clock s =? 0); [reflexivity|]. destruct (asm_fetch s) as [l|]; [|reflexivity].
destruct (lab_next s) as [t|] eqn:S; [|reflexivity]. cbn [option_map].
apply lab_next_clock in S as [nz C]. rewrite (IH (clock t)); [reflexivity|lia|reflexivity].
Qed.
End Mapped.

Lemma lab_next_align_dm s : good_dimindex a -> lab_next (align_dm s)=option_map align_dm (lab_next s).
Proof.
intros Hg. unfold lab_next, evaluate_body, asm_fetch, get_pc_value, get_ret_Loc. al_cbn.
repeat (split_goal; cbn beta iota zeta; al_cbn;
rewrite ?(asm_inst_align_dm _ _ Hg), ?reg_imm_align_dm, ?share_mem_op_align_dm_eq,
?mem_load_byte_aux_INTER, ?write_bytearray_INTER; al_cbn).
all: cbn [option_map]; try congruence; try reflexivity.
all: try (f_equal; apply state_eq_intro; al_cbn; reflexivity).
Qed.
Lemma lab_next_align_sdm s : good_dimindex a -> lab_next (align_sdm s)=option_map align_sdm (lab_next s).
Proof.
intros Hg. unfold lab_next, evaluate_body, asm_fetch, get_pc_value, get_ret_Loc. al_cbn.
repeat (split_goal; cbn beta iota zeta; al_cbn;
rewrite ?asm_inst_align_sdm, ?reg_imm_align_sdm, ?(share_mem_op_align_sdm_eq _ _ _ _ Hg); al_cbn).
all: cbn [option_map]; try congruence; try reflexivity.
all: try (f_equal; apply state_eq_intro; al_cbn; reflexivity).
Qed.
Theorem lab_weight_align s : good_dimindex a -> lab_weight cost (align_dm (align_sdm s))=lab_weight cost s.
Proof.
intros Hg. rewrite (lab_weight_map align_dm); [apply (lab_weight_map align_sdm)|..]; try (intros; reflexivity).
- intro; apply lab_next_align_sdm; exact Hg.
- intro; apply lab_next_align_dm; exact Hg.
Qed.

(** ** More clock *)
Lemma lab_next_set_clock s K : clock s<>0 -> K<>0 ->
lab_next (set_clock K s)=option_map (set_clock (K-1)) (lab_next s).
Proof.
intros nz Knz. unfold lab_next, evaluate_body, asm_fetch, get_pc_value, get_ret_Loc. al_cbn.
rewrite (proj2 (N.eqb_neq _ _) nz), (proj2 (N.eqb_neq _ _) Knz).
repeat (split_goal; cbn beta iota zeta; al_cbn;
rewrite ?asm_inst_with_clock, ?reg_imm_with_clock, ?share_mem_op_set_clock in *; al_cbn).
all: cbn [option_map]; try congruence; try reflexivity.
all: try (f_equal; apply state_eq_intro; al_cbn; reflexivity).
Qed.
Lemma lab_weight_done s r t k : evaluate s=(r,t) -> r<>TimeOut ->
lab_weight cost (set_clock (clock s+k) s)=lab_weight cost s.
Proof.
remember (clock s) as n eqn:E. revert s E. induction n as [n IH] using (well_founded_induction N.lt_wf_0). intros s -> run ok.
destruct (N.eq_dec (clock s) 0) as [z|nz].
{ rewrite evaluate_def,z in run. injection run as <- _. congruence. }
rewrite (lab_weight_eqn cost (set_clock (clock s+k) s)),(lab_weight_eqn cost s).
change (clock (set_clock (clock s+k) s)) with (clock s+k). change (asm_fetch (set_clock (clock s+k) s)) with (asm_fetch s).
rewrite (proj2 (N.eqb_neq _ _) nz),(proj2 (N.eqb_neq (clock s+k) 0)) by lia.
destruct (asm_fetch s) as [l|]; [|reflexivity]. rewrite lab_next_set_clock by lia.
destruct (lab_next s) as [u|] eqn:S; [|reflexivity]. cbn [option_map].
destruct (lab_next_clock _ _ S) as [_ C]. replace (clock s+k-1) with (clock u+k) by lia.
rewrite (IH (clock u)); [reflexivity|lia|reflexivity|rewrite <- (evaluate_next _ _ S); exact run|exact ok].
Qed.

(** ** The filter *)
Lemma skips_weight : forall k s K,all_skips (pc s) (code s) k -> failed s=false ->
lab_weight cost (set_clock K (set_pc (pc s+k) s))<=lab_weight cost (set_clock (K+k) s).
Proof.
intros k; induction k as [|k IH] using N.peano_ind; intros s K S ok.
{ rewrite !N.add_0_r. destruct s; apply N.le_refl. }
destruct S as [A B]. destruct (B 0 ltac:(lia)) as (x & y & F0). rewrite N.add_0_r in F0.
destruct (one_step_run cost s _ _ (K+N.succ k) (step_skip s x y F0 ok) ltac:(lia)) as [_ W]. rewrite W.
replace (K+N.succ k-1) with (K+k) by lia.
specialize (IH (inc_pc s) K). change (pc (inc_pc s)) with (pc s+1) in IH. change (code (inc_pc s)) with (code s) in IH.
replace (pc s+N.succ k) with (pc s+1+k) by lia.
change (set_clock K (set_pc (pc s+1+k) s)) with (set_clock K (set_pc (pc s+1+k) (inc_pc s))).
eapply N.le_trans; [apply IH; [split|exact ok]|lia].
- intros x' y'. replace (pc s+1+k) with (pc s+N.succ k) by lia. apply A.
- intros i Hi. replace (pc s+1+i) with (pc s+(i+1)) by lia. apply B. lia.
Qed.

Ltac next_goal Ec :=
unfold lab_next, evaluate_body; st_cbn; rewrite Ec;
unfold asm_fetch, get_pc_value, get_ret_Loc, reg_imm; st_cbn;
repeat (norm_goal; rw_eqs; norm_goal;
rewrite ?bd_some_none, ?bd_none_none; cbn beta iota zeta); reflexivity.

Lemma filter_next s1 t1 s2 kk : state_rel s1 t1 -> all_skips (pc t1) (code t1) kk ->
asm_fetch_aux (pc t1+kk) (code t1)=asm_fetch_aux (adjust_pc (pc t1) (code t1)) (filter_skip (code t1)) ->
lab_next s1=Some s2 -> exists t2,lab_next (set_pc (pc t1+kk) t1)=Some t2 /\ state_rel s2 t2.
Proof.
intros ((s1c & -> & Hc) & Hf) S E0 H. apply not_true_is_false in Hf.
unfold lab_next, evaluate_body in H. st_cbn.
destruct (clock t1 =? 0) eqn:Ec; [discriminate H|].
unfold asm_fetch, get_pc_value, get_ret_Loc, reg_imm in H. st_cbn.
rewrite <- E0 in H. clear E0.
rewrite <- (get_lab_after_adjust _ _ _ S) in H.
repeat (split_hyp H; norm_H H).
all: try discriminate H.
all: injection H as <-; eexists; split; [next_goal Ec|];
split; [exists s1c; split; [apply state_eq_intro; st_cbn; frames; field_tac S
|st_cbn; frames; first [exact Hc|reflexivity]]
|st_cbn; frames; congruence].
Qed.

Lemma filter_weight : forall n s1 t1,clock s1=n -> state_rel s1 t1 ->
exists k,lab_weight cost s1<=lab_weight cost (set_clock (clock t1+k) t1).
Proof.
induction n as [n IH] using (well_founded_induction N.lt_wf_0). intros s1 t1 E R.
pose proof R as R0. destruct R0 as ((s1c & Es & Hc) & Hf). apply not_true_is_false in Hf.
assert (same:clock s1=clock t1) by (rewrite Es; reflexivity).
destruct (asm_fetch_aux_eq (pc t1) (code t1)) as (kk & E0 & S).
assert (fetch:asm_fetch s1=asm_fetch (set_pc (pc t1+kk) t1)) by (rewrite Es; symmetry; exact E0).
destruct (N.eq_dec (clock t1) 0) as [z|nz].
{ exists 0. rewrite lab_weight_eqn,same,z. apply N.le_0_l. }
rewrite lab_weight_eqn,same,(proj2 (N.eqb_neq _ _) nz),fetch.
destruct (asm_fetch (set_pc (pc t1+kk) t1)) as [l|] eqn:F; [|exists 0; apply N.le_0_l].
destruct (lab_next s1) as [s2|] eqn:N1.
- destruct (filter_next _ _ _ _ R S E0 N1) as (t2 & N2 & R2).
destruct (lab_next_clock _ _ N1) as [_ C1]. destruct (lab_next_clock _ _ N2) as [_ C2].
change (clock (set_pc (pc t1+kk) t1)) with (clock t1) in C2.
destruct (IH (clock s2) ltac:(lia) s2 t2 eq_refl R2) as (k & le).
exists (k+kk). rewrite N.add_assoc. eapply N.le_trans; [|apply (skips_weight kk t1 (clock t1+k) S Hf)].
pose proof (lab_next_set_clock (set_pc (pc t1+kk) t1) (clock t1+k) nz ltac:(lia)) as N3.
rewrite N2 in N3. cbn [option_map] in N3.
rewrite (lab_weight_next cost (set_clock (clock t1+k) (set_pc (pc t1+kk) t1)) _ l F N3).
replace (clock t1+k-1) with (clock t2+k) by lia. lia.
- exists kk. eapply N.le_trans; [|apply (skips_weight kk t1 (clock t1) S Hf)].
rewrite (lab_weight_eqn cost (set_clock (clock t1) (set_pc (pc t1+kk) t1))).
change (clock (set_clock (clock t1) (set_pc (pc t1+kk) t1))) with (clock t1).
change (asm_fetch (set_clock (clock t1) (set_pc (pc t1+kk) t1))) with (asm_fetch (set_pc (pc t1+kk) t1)).
rewrite F,(proj2 (N.eqb_neq _ _) nz). lia.
Qed.

(** At the clock of a finished run, dropping the Skip lines never adds weight. *)
Theorem filtered_weight filtered original fuel r u : state_rel filtered original ->
evaluate (set_clock fuel original)=(r,u) -> r<>TimeOut ->
lab_weight cost (set_clock fuel filtered)<=lab_weight cost (set_clock fuel original).
Proof.
intros R run ok.
assert (R' : state_rel (set_clock fuel filtered) (set_clock fuel original)).
{ destruct R as [(cc & -> & comp) fine]. split; [exists cc; split; [reflexivity|exact comp]|exact fine]. }
destruct (filter_weight _ _ _ eq_refl R') as (k & le).
rewrite (lab_weight_done _ _ _ k run ok) in le. exact le.
Qed.
End Transfer.
End Qz2e3e.

Module Qz2e3f.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

(** The compiler's installed-state witness carries the same layout that
    deterministic label resolution produces on the filtered sections. *)
Import Qz1f2 Qz1f3 Qz2e37 Qz2e3e.
Section Entry.
Context {a : N} {B C Ffi : Type}.
Theorem weighted_aligned_entry (cost:work a->N) : forall (mc_conf : machine_config a B C) (code : list (sec a))
(coracle : N -> config * list (sec a)) (c c' : config) (asm_conf : asm_config a) bytes (ms : B)
cbspace (t : asm_state a) m dm sdm i (ffi : ffi_state Ffi),
mc_conf_ok mc_conf /\
(no_share_mem_inst code ->
compiler_oracle_ok coracle c'.(labels) (LENGTH bytes) asm_conf mc_conf.(ffi_names)) /\
good_code (asmProps.config mc_conf.(target)) (@LN (spt N)) code /\
asm_conf = asmProps.config mc_conf.(target) /\
c.(labels) = LN /\ c.(pos) = 0 /\
lab_to_target.compile asm_conf c code = SOME (bytes, c') /\
c'.(lab_to_target.ffi_names) = SOME mc_conf.(ffi_names) /\
good_init_state mc_conf ms bytes cbspace t m dm sdm /\
MAP (fun rec => w2n (get_pc mc_conf.(target) ms) + entry_pc rec) c'.(shmem_extra) =
DROP i (MAP w2n mc_conf.(ffi_entry_pcs)) /\
mc_conf.(mmio_info) =
ZIP (GENLIST (fun index => index + i) (LENGTH c'.(shmem_extra)),
MAP (fun rec => (nbytes rec, (Addr (addr_reg rec) (n2w (addr_off rec)),
(reg rec, (n2w (exit_pc rec) + get_pc mc_conf.(target) ms)%w)))) c'.(shmem_extra)) /\
no_install_or_no_share_mem code mc_conf.(ffi_names) /\
mmio_pcs_min_index mc_conf.(ffi_names) = SOME i /\
cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword a /\
(forall ffis, c.(lab_to_target.ffi_names) = SOME ffis ->
EVERY (fun x => ⌜exists s, x = ExtCall s⌝) ffis) ->
forall ticks out u,
let original := make_init mc_conf ffi t m dm sdm ms code (lab_to_target.compile asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace coracle in
labSem.evaluate (labSem.set_clock ticks (align_dm (align_sdm original)))=(Halt out,u) ->
exists layout labs,
remove_labels (init_clock c) asm_conf 0 LN (TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\
let filtered := make_init mc_conf ffi t m dm sdm ms (filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace ((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle) in
state_rel (mc_conf,(layout,(labs,get_pc mc_conf.(target) ms))) filtered t ms /\ oracle_tie mc_conf ms filtered /\
exists v,labSem.evaluate (labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u /\
lab_weight cost (labSem.set_clock ticks filtered)<=lab_weight cost (labSem.set_clock ticks (align_dm (align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre ticks out u orig run.
destruct (priced_lab_entry mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)
as (layout & labs & check & machine & tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof (proj1 (proj1 pre)) as dim. pose proof run as whole.
change (labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u)) in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct (labSem.evaluate (labSem.set_clock ticks orig)) as [r v] eqn:E.
injection run as -> <-.
change (labSem.ffi (align_dm (align_sdm v))) with (labSem.ffi v).
match goal with |- exists w,labSem.evaluate (labSem.set_clock ticks ?f)=_ /\ _ =>
assert (Rel:lab_filterProof.state_rel f orig) end.
{ split;[exists (compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro; try reflexivity. cbn [orig make_init labSem.pc]. rewrite lab_filterProof.adjust_pc_0; reflexivity. }
destruct (filtered_halt_within _ _ _ _ _ Rel E) as (w & halt & trace). exists w. split;[exact halt|]. split;[exact trace|].
change (labSem.set_clock ticks (align_dm (align_sdm orig))) with (align_dm (align_sdm (labSem.set_clock ticks orig))).
rewrite (lab_weight_align cost (labSem.set_clock ticks orig) dim).
exact (filtered_weight cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.

End Entry.
End Qz2e3f.

Module Qz2e40.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

(** The compiler's installed-state witness carries the same layout that
    deterministic label resolution produces on the filtered sections. *)
Import Qz1f2 Qz1f3.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qzf6.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import Qz1f4 Qz1f5 Qzf8 Qz1f6 Qze9.
Import LabPrice Qzef Qzf3 Qzf7 Qzf5 Qz1f7.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import Qz2e33 Qz2e37 Qz2e3a Qz2e3d Qz2e3f.

(** The weighted count: a halting Lab run from the installed state takes at
    most its weight in native steps, for any cost that covers the layout. *)
Theorem weighted_run_halts cost input ms ticks out u : guest_covered cost=true ->
target_state_rel riscvTarget bootstrapEndpoint ms ->
labSem.evaluate(labSem.set_clock ticks (guest_lab_start input ms))=(Halt out,u) ->
native_halts input ms (lab_weight cost (labSem.set_clock ticks (guest_lab_start input ms))).
Proof.
intros checked R run.
set (mc:=machineConfig baselineSubmission).
pose proof (baseline_pan_installed ms R) as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as (ast & mem & ptr & dm & sdm & Hp & Hgis & Hshared & A2 & A4 & Ab & le & room & disj & B0 & B1 & B2 & B3 & B4 & bits & names & meta).
destruct (meta baselineFirst baseline_mmio_min_index) as (map_ok & mmio & size).
destruct target_config_binding as (_ & F & Sh).
assert (pos:lab_to_target.pos guest_target_config=LENGTH nativeCode).
{ pose proof (backendProof.compile_lab_LENGTH ac baseline_lab_config (filter_skip Sections.sections) nativeCode guest_target_config guest_lab_compilation) as P.
change (lab_to_target.pos baseline_lab_config) with 0 in P. rewrite N.add_0_r in P;exact P. }
assert (oracle:init_defs.compiler_oracle_ok (fun _=>(guest_target_config,[])) (labels guest_target_config) (LENGTH nativeCode) ac (targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact (conj eq_refl (conj pos F)). }
destruct (weighted_aligned_entry cost mc Sections.sections (fun _=>(guest_target_config,[]))
baseline_lab_config guest_target_config ac nativeCode ms 3788 bootstrapEndpoint (packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst (sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact guest_native_code_good|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact guest_lab_compilation|];split;[exact F|];
split;[exact (baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact guest_no_install|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
ticks out u run) as (layout & labs & check & machine & tie & v & halt & trace & light).
match type of machine with state_rel (_,(_,(_,?pc))) ?s ?a _ => set (st:=s) in *; set (p:=pc) in *; set (aa:=a) in * end.
pose proof (check_layout_covers cost _ _ (sr_code_similar (proj1 (state_rel_iff _ _ _ _ _ _ _) machine))
(guest_covered_layout cost layout labs checked check)) as covered.
destruct (weighted_layout_bound cost p layout labs _ covered (labSem.set_clock ticks st) (Halt out) v eq_refl halt
ltac:(discriminate) mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine)) as (steps & ms' & B & done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End Qz2e40.

Module Qz2e41.
Import ZArith NArith List Bool Lia.
Import Base.
Import words.
Import alist sptree.

Import stackLang.
Import Qz2e24 Qz2e25 Qz2e27 Qz2e38.
Import ListNotations.
Open Scope Z_scope.

(** The check of IRBackCheck with a cost for each kind of Lab instruction.
    The table data are the same: mk_data, body, table_of. *)
Definition check_wraw {a} (W:kinds a) R T (F:option price) (p:prog a) := match F,p with
| Some F,Seq _ y=>below (wcost W R T y) (Some F) | _,_=>true end.
Definition check_wone {a} (W:kinds a) R T (f:N*prog a) : bool := let '(i,p) := f in
(below (wcost W R T p) (whole T i) && under_any (whole T i) (any T) && check_wraw W R T (raw T i) p)%bool.
Definition check_wtable {a} (W:kinds a) R (d:table_data) (ds:list (N*prog a)) : bool :=
let T := table_of d in List.forallb (check_wone W R T) ds.

Lemma check_wone_sound {a} (W:kinds a) R T i p : check_wone W R T (i,p)=true -> wcovers W R T i p.
Proof.
cbn [check_wone]; rewrite !andb_true_iff; intros ((A & B) & C).
apply below_sound in A as (D & P & ED & EP & le). split.
- exists D,P; repeat (split; [assumption|]). intros G EG.
rewrite EP, EG in B; exact (pleb_sound _ _ B).
- intros x y F -> EF; rewrite EF in C; cbn [check_wraw] in C.
apply below_sound in C as (K & F' & EK & [= <-] & le'); exists K; auto.
Qed.
Theorem check_wtable_sound {a} (W:kinds a) R d ds : check_wtable W R d ds=true ->
forall i p,lookup i (fromAList ds)=Some p -> wcovers W R (table_of d) i p.
Proof.
intros H i p E; rewrite sptree.lookup_fromAList in E; apply ALOOKUP_In in E.
apply check_wone_sound. exact (proj1 (List.forallb_forall _ _) H _ E).
Qed.
(** Lists checked in parts, in separate files if need be. *)



(** Functions that fail: number, computed and claimed price, and the same for
    the part after the first Seq when a raw price is claimed. *)



(** * Small programs, with a different cost for each kind *)
Section Tests.
Let W : kinds 64 := mk_kinds (fun i=>match i with asm.Skip=>3 | _=>10 end)%N 5 7 (fun _=>11%N) 2 4 6 20 9.
Let f0 : prog 64 := Seq (stackLang.LocValue 1 2 3) (Return 0).
Let f1 : prog 64 := Seq Tick (Call (Some(Skip,(0,(1,1)))) (inl 0) None)%N.
Let f2 : prog 64 := Seq f1 (RawCall 0)%N.
Let f3 : prog 64 := Call None (inr 5)%N None.
Let f4 : prog 64 := Seq (stackLang.Inst (asm.Const 1 (n2w 0)))
(Seq (Loop (If asm.Equal 1 (asm.Reg 2) (stackLang.Break 0) Tick)) (Return 0)).
Let ds := [(0,f0);(1,Seq f1 (Return 0));(2,f2);(3,f3);(4,f4)]%N.
Let ret z := body (Some z) None None.
Let tab z0 r0 z1 z2 z3 z4 A := mk_data [(0%N,ret z0,r0);(1%N,ret z1,None);(2%N,ret z2,None);
(3%N,ret z3,None);(4%N,ret z4,None)] A.
Let ok z0 r0 z1 z2 z3 z4 A := check_wtable W 20 (tab z0 r0 z1 z2 z3 z4 A) ds.


(** Each entry one too low; no raw price; any too low; no any. *)






(** The jump back needs a rate of at least 2 in the empty round. *)
Example rounds : let T := table_of (mk_data [] None) in let p : prog 64 := Loop (stackLang.Continue 0) in
wcost W 1 T p=None /\ wcost W 2 T p=Some nothing.
Proof. vm_compute; split; reflexivity. Qed.
End Tests.
End Qz2e41.

Module Qz2e42.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e37.
Section WeightedLeaves.
Context {a : N} {c ffi_t : Type} (cost:work a->N) (R:Z).
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.




Lemma weigh_Skip s : wcredited cost R (only_next 0) (Skip, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
exists 0%Z,0,t1. split; [reflexivity|]. split; [unfold spent; cbn [snd clock empty_env]; rewrite Z.sub_diag, Z.mul_0_r; lia|]. cbn [wpost halt_view OPTION_MAP]. post_split;
try reflexivity; try apply isPREFIX_REFL; [apply paid_refl|].
split; [|exact Hs]. cbn [flatten FST fst]. rewrite append_List. cbn. lia.
Qed.

Lemma weigh_Halt v s : wcredited cost R (mk_price None None None (Some (Z.of_N (cost (inr labLang.Halt)))) [] []) (stackLang.Halt v, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var v s) as [w|] eqn:Ev; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split. cbn [call_args] in Hca. apply bool_decide_spec in Hca. subst v.
unfold get_var in Ev. pose proof (sr_regs _ _ _ _ Hs Ev) as Reg.
exists (Z.of_N (cost (inr labLang.Halt))),(cost (inr labLang.Halt)).
destruct w as [w|n1 n2].
- eexists. split; [reflexivity|]. split; [unfold spent; cbn [snd clock empty_env]; rewrite Z.sub_diag, Z.mul_0_r; lia|]. cbn [wpost halt_view]. split.
+ eapply halted_halt; [eassumption|exact Reg].
+ sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
- (* halting on a code label is an error of Lab *)
exists (labSem.set_clock (labSem.clock t1+1) t1). split; [reflexivity|]. split; [unfold spent; cbn [snd clock empty_env]; rewrite Z.sub_diag, Z.mul_0_r; lia|].
cbn [wpost halt_view]. split; [|sr_destruct Hs; lab_cbn; stk_fields; exact Hffi].
match goal with F:asm_fetch_aux _ _=Some (LabAsm labLang.Halt _ _ _) |- _=>rename F into Hf end.
exact (halted_halt_loc cost t1 _ _ _ _ _ Hf Reg).
Qed.

Lemma weigh_Inst i s : wcredited cost R (only_next (Z.of_N (cost (inl (Asmi (asm.Inst i)))))) (stackLang.Inst i, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (inst i s) as [s'|] eqn:Ei; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split. pose proof (inst_correct i s s' t1 (conj Ei Hs)) as Hs'.
pose proof (sr_failed _ _ Hs') as Hf.
pose proof (asm_inst_consts i t1) as (Ip & Icd & Ick & Iffi & _ & _ & _ & _ & Iptr & Ilen & Iptr2 & Ilen2 & Ilink).
assert (same:clock s'=clock s).
{ pose proof (sr_clock _ _ Hs) as A. pose proof (sr_clock _ _ Hs') as B. congruence. }
eexists _,(cost (inl (Asmi (asm.Inst i)))),(inc_pc (asm_inst i t1)). split; [reflexivity|]. split; [cbn [snd]; unfold spent; rewrite same, Z.sub_diag, Z.mul_0_r; lia|].
cbn [wpost halt_view OPTION_MAP]. post_split.
- apply paid_step; [eapply step_inst; [eassumption|exact Hf]|cbn; rewrite Ick; lia].
- exact Ilen.
- exact Iptr.
- exact Ilen2.
- exact Iptr2.
- exact Ilink.
- cbn [inc_pc set_pc labSem.code]. rewrite Icd. apply isPREFIX_REFL.
- split.
+ cbn [inc_pc set_pc pc]. rewrite Ip. cbn. lia.
+ sr_destruct Hs'. sr_split; try assumption.
Qed.

Lemma weigh_Tick s : wcredited cost R (only_next (Z.of_N (cost (inl (Asmi (asm.Inst asm.Skip))))-R)) (Tick, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc. pose proof (sr_failed _ _ Hs) as Hf.
destruct (clock s =? 0) eqn:Ec; injection He as <- <-; [congruence|].
apply N.eqb_neq in Ec.
eexists _,(cost (inl (Asmi (asm.Inst asm.Skip)))),(inc_pc (labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent; cbn [snd dec_clock set_clock clock]; replace (Z.of_N (clock s)-Z.of_N (clock s-1))%Z with 1%Z by lia; lia|].
cbn [wpost halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
- exact (paid_tick cost t1 _ (inc_pc t1) (step_skip t1 _ _ ltac:(eassumption) Hf) eq_refl).
- split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), state_rel_dec_clock, Hs.
Qed.
End WeightedLeaves.
End Qz2e42.

Module Qz2e43.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e28 Qz2e37 Qz2e42 Qz2e38 Qz2e29.
Import ZArith.
Open Scope N_scope.

Section WeightedBlocks.
Context {a : N} {c ffi_t : Type} (cost:work a->N) (R:Z).
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac weigh_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.



(** Jumps out of the code: a missing label is an error of Lab, where the state itself is the end. *)
Lemma weigh_exit (s:stackSem.state a c ffi_t) (t1:labSem.state a c ffi_t) r lines n0 cs bs L1 L2 x :
state_rel s t1 -> OPTION_MAP (fun w => result_view w n0 cs bs) r = SOME (Vloc L1 L2) -> halt_view r = NONE ->
(forall p,loc_to_pc L1 L2 (labSem.code t1)=Some p -> one_step t1 x (upd_pc p t1)) ->
exists t2,wpost cost r s t1 t2 (cost x) lines n0 cs bs.
Proof.
intros Hs Hv Hh Hstep. unfold wpost. rewrite Hh, Hv.
destruct (loc_to_pc L1 L2 (labSem.code t1)) as [p|] eqn:El.
- exists (upd_pc p t1). post_split; try reflexivity; try apply isPREFIX_REFL.
+ exact (paid_step cost _ _ _ (Hstep p eq_refl) (N.le_add_r (labSem.clock t1) 1)).
+ split; [intros n1 Hn1; exact (sr_code_loc _ _ _ Hs Hn1)|].
intros w Hw. cbn [upd_pc set_pc labSem.code pc] in Hw |- *. rewrite El in Hw. injection Hw as <-.
split; [reflexivity|apply state_rel_with_pc, Hs].
- exists t1. post_split; try reflexivity; try apply isPREFIX_REFL.
+ exact (paid_weaken cost _ _ _ _ (N.le_0_l _) (paid_refl cost t1)).
+ split; [intros n1 Hn1; exact (sr_code_loc _ _ _ Hs Hn1)|]. intros w Hw. rewrite El in Hw. discriminate.
Qed.

Ltac same_clock := unfold spent; cbn [snd clock set_var set_regs set_code_buffer set_ffi set_memory]; rewrite ?Z.sub_diag, ?Z.mul_0_r; lia.

Lemma weigh_Return n0 s : wcredited cost R (only_return (Z.of_N (cost (inl (Asmi (JumpReg n0)))))) (Return n0, s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var n0 s) as [[w|l1 l2]|] eqn:Ev; injection He as <- <-; try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof (sr_regs _ _ _ _ Hs Ev) as Er.
destruct (weigh_exit s t1 (Some (Result (Loc l1 l2))) (append (FST (flatten t (Return n0) n l cs bs))) n cs bs l1 l2 _ Hs eq_refl eq_refl
(fun p => step_jumpreg t1 n0 _ _ l1 l2 p ltac:(eassumption) Er)) as [t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Raise n0 s : wcredited cost R (only_raise (Z.of_N (cost (inl (Asmi (JumpReg n0)))))) (Raise n0, s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var n0 s) as [[w|l1 l2]|] eqn:Ev; injection He as <- <-; try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof (sr_regs _ _ _ _ Hs Ev) as Er.
destruct (weigh_exit s t1 (Some (Exception (Loc l1 l2))) (append (FST (flatten t (Raise n0) n l cs bs))) n cs bs l1 l2 _ Hs eq_refl eq_refl
(fun p => step_jumpreg t1 n0 _ _ l1 l2 p ltac:(eassumption) Er)) as [t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
(** The cost of a jump may not depend on its label here. *)
Lemma weigh_Break j k s : (forall lb,cost (inr (Jump lb))=j) -> wcredited cost R (only_break k (Z.of_N j)) (stackLang.Break k, s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
fl_norm Hci. ci_split.
destruct (weigh_exit s t1 (Some (stackSem.Break k)) (append (FST (flatten t (stackLang.Break k) n l cs bs))) n cs bs n (find_lab k bs) _ Hs eq_refl eq_refl
(fun p => step_jump t1 n (find_lab k bs) _ _ _ p ltac:(eassumption))) as [t2 Hp].
rewrite all in Hp. exists (Z.of_N j),j,t2. split; [apply level_at_same|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Continue k s : wcredited cost R (only_continue k 0) (stackLang.Continue k, s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
fl_norm Hci. exists 0%Z,0,t1. split; [apply level_at_same|]. split; [same_clock|].
cbn [wpost halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL; [apply paid_refl|].
split; [exact Hs|exact Hci].
Qed.
Lemma weigh_LocValue v r0 l1 l2 s : (forall r lb,cost (inr (labLang.LocValue r lb))=v) ->
wcredited cost R (only_next (Z.of_N v)) (stackLang.LocValue r0 l1 l2, s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (classical_dec _) as [Hlc|]; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split. destruct (loc_check_IMP_loc_to_pc s t1 l1 l2 (conj Hlc Hs)) as [q Hv].
exists (Z.of_N v),v,(inc_pc (upd_reg r0 (Loc l1 l2) t1)). split; [reflexivity|]. split; [same_clock|].
cbn [wpost halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
- rewrite <- (all r0 (Lab l1 l2)). apply paid_step; [eapply step_locvalue; eassumption|cbn; lia].
- split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs.
Qed.
Lemma weigh_CodeBufferWrite r1 r2 s : wcredited cost R (only_next (Z.of_N (cost (inl (Cbw r1 r2))))) (CodeBufferWrite r1 r2, s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
destruct (FLOOKUP (regs s) r1) as [[w1|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) r2) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
destruct (buffer_write (code_buffer s) w1 (w2w w2)) as [cb|] eqn:Eb; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split.
pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
assert (Eb' : buffer_write (labSem.code_buffer t1) w1 (w2w w2)=Some cb).
{ replace (labSem.code_buffer t1) with (code_buffer s) by (sr_destruct Hs; exact Hcb). exact Eb. }
eexists _,_,(inc_pc (labSem.set_code_buffer cb t1)). split; [reflexivity|]. split; cycle 1.
- cbn [wpost halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ apply paid_step; [exact (step_cbw t1 r1 r2 _ _ w1 w2 cb ltac:(eassumption) R1 R2 Eb')|cbn; lia].
+ split; [cbn; lia|]. sr_destruct Hs. sr_split; try assumption; reflexivity.
- same_clock.
Qed.
(** An access that ends the run is paid too. *)
Lemma weigh_ShMemOp op h r0 ad0 s : (0<=R)%Z -> (forall r ad,cost (inl (ShareMem op r ad))=h) ->
wcredited cost R (mk_price (Some (Z.of_N h-R)%Z) None None (Some (Z.of_N h)) [] []) (ShMemOp op r0 ad0, s).
Proof.
intros pos all. weigh_intro.
pose proof (evaluate_clock _ _ _ _ He) as less. destruct ad0 as [ad w]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite word_exp_addr in He.
destruct (FLOOKUP (regs s) ad) as [[v|]|] eqn:Ead; try (injection He as <- <-; congruence).
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0; [injection He as <- <-; congruence|].
apply N.eqb_neq in Ec0. pose proof (shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr) as Hok.
unfold shm_ok in Hok. destruct r as [x|].
- destruct x; try contradiction. destruct Hok as [Hsh Hf].
eexists (Z.of_N h),h,_. split; [reflexivity|]. split; [unfold spent; cbn [snd]; nia|]. cbn [wpost halt_view]. split.
+ rewrite <- (all r0 (Addr ad w)). eapply halted_shm; [eassumption|exact Hsh].
+ rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as (f & l' & t' & Hsh & Hsr & Hpc & Hcd & Hck & R1 & R2 & R3 & R4 & R5).
assert (Hc2 : labSem.clock t'=clock s2) by exact (sr_clock _ _ Hsr).
exists (Z.of_N h-R)%Z,h,(set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')).
split; [reflexivity|]. split; [unfold spent; cbn [snd]; replace (Z.of_N (clock s)-Z.of_N (clock s2))%Z with 1%Z by lia; lia|].
cbn [wpost halt_view OPTION_MAP]. post_split; try assumption.
+ rewrite <- (all r0 (Addr ad w)). apply paid_step; [eapply step_shm; [eassumption|exact Hsh]|].
change (labSem.clock t1<=labSem.clock t'+1). lia.
+ cbn. rewrite Hcd. apply isPREFIX_REFL.
+ split; [|exact Hsr]. cbn [pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.
(** The link register is set, then the call is made. *)
Lemma weigh_FFI lv idx ptr len ptr2 len2 ret s : (forall r lb,cost (inr (labLang.LocValue r lb))=lv) ->
let e := Z.of_N (lv+cost (inr (CallFFI idx))) in
wcredited cost R (mk_price (Some e) None None (Some e) [] []) (FFI idx ptr len ptr2 len2 ret, s).
Proof.
intros all e. weigh_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
cbn [call_args] in Hca. repeat (apply Bool.andb_true_iff in Hca as [Hca ?]).
repeat match goal with H : bool_decide (_ = _) = true |- _ => apply bool_decide_spec in H; subst end.
pose proof Hs as Hs'. sr_destruct Hs'.
destruct (FLOOKUP (regs s) (len_reg t1)) as [[w|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) (ptr_reg t1)) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) (len2_reg t1)) as [[w3|]|] eqn:E3; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) (ptr2_reg t1)) as [[w4|]|] eqn:E4; try (injection He as <- <-; congruence).
destruct (read_bytearray w2 (w2n w) (mem_load_byte_aux (memory s) (mdomain s) (be s))) as [bytes|] eqn:B1;
[|injection He as <- <-; congruence].
destruct (read_bytearray w4 (w2n w3) (mem_load_byte_aux (memory s) (mdomain s) (be s))) as [bytes2|] eqn:B2;
[|injection He as <- <-; congruence].
fl_norm Hci. ci_split.
match goal with Hl : loc_to_pc n l (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
set (ta := inc_pc (upd_reg (link_reg t1) (Loc n l) t1)).
assert (Rta : forall k, k <> link_reg t1 -> labSem.regs ta k = labSem.regs t1 k).
{ intros k Hk. subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs].
rewrite APPLY_UPDATE_THM. destruct (decide (link_reg t1 = k)); [congruence|reflexivity]. }
assert (Hlink : labSem.regs ta (link_reg t1) = Loc n l).
{ subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs]. rewrite APPLY_UPDATE_THM.
destruct (decide (link_reg t1 = link_reg t1)); [reflexivity|congruence]. }
assert (first : paid cost t1 ta lv).
{ rewrite <- (all (link_reg t1) (Lab n l)). apply paid_step; [eapply step_locvalue; eassumption|cbn; lia]. }
assert (Q1 : labSem.regs ta (len_reg ta)=Word w) by (change (len_reg ta) with (len_reg t1); rewrite Rta by congruence; exact (sr_regs _ _ _ _ Hs E1)).
assert (Q2 : labSem.regs ta (ptr_reg ta)=Word w2) by (change (ptr_reg ta) with (ptr_reg t1); rewrite Rta by congruence; exact (sr_regs _ _ _ _ Hs E2)).
assert (Q3 : labSem.regs ta (len2_reg ta)=Word w3) by (change (len2_reg ta) with (len2_reg t1); rewrite Rta by congruence; exact (sr_regs _ _ _ _ Hs E3)).
assert (Q4 : labSem.regs ta (ptr2_reg ta)=Word w4) by (change (ptr2_reg ta) with (ptr2_reg t1); rewrite Rta by congruence; exact (sr_regs _ _ _ _ Hs E4)).
assert (M1 : read_bytearray w2 (w2n w) (mem_load_byte_aux (mem ta) (mem_domain ta) (labSem.be ta))=Some bytes).
{ change (mem ta) with (mem t1). change (mem_domain ta) with (mem_domain t1). change (labSem.be ta) with (labSem.be t1).
rewrite Hmem, Hmd, Hbe. exact B1. }
assert (M2 : read_bytearray w4 (w2n w3) (mem_load_byte_aux (mem ta) (mem_domain ta) (labSem.be ta))=Some bytes2).
{ change (mem ta) with (mem t1). change (mem_domain ta) with (mem_domain t1). change (labSem.be ta) with (labSem.be t1).
rewrite Hmem, Hmd, Hbe. exact B2. }
assert (ev : labSem.ffi ta=ffi s) by exact Hffi.
assert (Fc : asm_fetch ta=Some (LabAsm (CallFFI idx) (n2w 0) [] 0)) by (subst ta; cbn; eassumption).
destruct (call_FFI (ffi s) (ExtCall idx) bytes bytes2) as [new_ffi new_bytes|outcome] eqn:Ecf;
injection He as <- <-; rewrite <- ev in Ecf.
- set (t2 := labSem.mk_state
(fun a0 => targetSem.get_reg_value (io_regs t1 0 (ExtCall idx) a0) (labSem.regs ta a0) Word)
(fun n => io_fp_regs t1 0 n)
(write_bytearray w4 new_bytes (memory s) (mdomain s) (be s))
(mdomain s) (shared_mem_domain t1) (pc t1 + 1 + 1) (be s) new_ffi
(shift_seq 1 (io_regs t1)) (cc_regs t1) (shift_seq 1 (io_fp_regs t1)) (cc_fp_regs t1)
(labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1)
(labSem.clock t1) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1)
(link_reg t1)).
assert (same : ffi_state_after ta idx new_ffi new_bytes w4 (pc t1+1+1) (labSem.clock t1)=t2).
{ unfold ffi_state_after. change (mem ta) with (mem t1). change (mem_domain ta) with (mem_domain t1).
change (labSem.be ta) with (labSem.be t1). rewrite Hmem, Hmd, Hbe. reflexivity. }
exists e,(lv+cost (inr (CallFFI idx))),t2. split; [reflexivity|]. split; [subst e; same_clock|].
cbn [wpost halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ apply (paid_trans cost _ _ _ _ _ first). rewrite <- same.
apply paid_step; [|change (labSem.clock t1<=labSem.clock t1+1); lia].
exact (step_callffi ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll new_ffi new_bytes _ Ecf).
+ split; [cbn; lia|].
subst t2. unfold state_rel. lab_cbn. stk_fields.
refine (conj _ (conj _ (conj eq_refl (conj eq_refl (conj Hsmd (conj eq_refl (conj eq_refl (conj Hclk
(conj Hcode (conj Hdom (conj Hsok (conj Hfail (conj Hl1 (conj Hl2 (conj Hl3 (conj Hl4 (conj Hlsr
(conj _ (conj Hcc (conj Hal (conj Hsal (conj Hcb (conj Hcomp (conj Hco (conj Hcos (conj Hus
(conj Hust (conj Hua Hgd)))))))))))))))))))))))))))).
* intros k v Hk. rewrite FLOOKUP_DRESTRICT in Hk. destruct (classical_dec _) as [Hin|]; [|discriminate].
rewrite (Hio k (ExtCall idx) 0 Hin). cbn [targetSem.get_reg_value].
rewrite Rta by (intros ->; exact (Hlsr Hin)). exact (Hregs k v Hk).
* intros k v Hk. discriminate Hk.
* intros k i n0 Hk. unfold shift_seq. exact (Hio k i (n0 + 1) Hk).
- eexists e,(lv+cost (inr (CallFFI idx))),_. split; [reflexivity|]. split; [subst e; same_clock|]. cbn [wpost halt_view]. split.
+ eapply (halted_after cost); [exact first|].
exact (halted_callffi cost ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll outcome Ecf).
+ exact Hffi.
Qed.
End WeightedBlocks.

Theorem wcredited_leaf {a c ffi_t} (W:kinds a) R T p P (s:stackSem.state a c ffi_t) : (0<=R)%Z -> leaf p=true ->
wcost W R T p=Some P -> wcredited (kind_cost W) R P (p,s).
Proof.
intros pos L E. destruct p; cbn [leaf] in L; try discriminate L; cbn [wcost] in E; injection E as <-.
all: first [exact (weigh_Skip (kind_cost W) R s)|exact (weigh_Inst (kind_cost W) R _ s)|exact (weigh_Tick (kind_cost W) R s)
|exact (weigh_Halt (kind_cost W) R _ s)|exact (weigh_Return (kind_cost W) R _ s)|exact (weigh_Raise (kind_cost W) R _ s)
|exact (weigh_Continue (kind_cost W) R _ s)|exact (weigh_CodeBufferWrite (kind_cost W) R _ _ s)
|exact (weigh_Break (kind_cost W) R (k_jump W) _ s (fun _=>eq_refl))
|exact (weigh_LocValue (kind_cost W) R (k_loc W) _ _ _ s (fun _ _=>eq_refl))
|exact (weigh_ShMemOp (kind_cost W) R _ (k_share W _) _ _ s pos (fun _ _=>eq_refl))
|exact (weigh_FFI (kind_cost W) R (k_loc W) _ _ _ _ _ _ s (fun _ _=>eq_refl))].
Qed.
End Qz2e43.

Module Qz2e44.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e28 Qz2e37 Qz2e42 Qz2e38.
Import ZArith.
Open Scope N_scope.

Section WeightedSequence.
Context {a : N} {c ffi_t : Type} (W:kinds a) (R:Z).
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Theorem wcredited_seq P Q c1 c2 s : wcredited (kind_cost W) R P (c1,s) ->
(forall u, evaluate(c1,s)=(None,u) -> wcredited (kind_cost W) R Q (c2,u)) -> wcredited (kind_cost W) R (pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He.
destruct (evaluate (c1, s)) as [res1 s1] eqn:E1.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [flatten] in Hci.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
assert (Hci1 : code_installed (pc t1) (append xs) (labSem.code t1) /\
code_installed (pc t1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH (FILTER (negb ∘ is_Label) (append (FST (if t then
(Append (Append xs (List [Label n 1 0])) ys, (nr1 || nr2, m2))
else (Append xs ys, (nr1 || nr2, m2)))))) =
LENGTH (FILTER (negb ∘ is_Label) (append xs)) + LENGTH (FILTER (negb ∘ is_Label) (append ys))).
{ destruct t; cbn [FST fst] in Hci |- *; rewrite ?append_Append, ?append_List in Hci |- *;
rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
apply code_installed_append_imp in Hci as [Hx Hy]; (split; [exact Hx|]);
[cbn [code_installed is_Label] in Hy; destruct Hy as [_ Hy]|];
(split; [exact Hy|]); rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|]; reflexivity. }
destruct Hci1 as (Hx & Hy & Hlen).
destruct res1 as [x|].
- injection He as <- <-.
destruct (first false (SOME x) s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (b1 & ck & t2 & price1 & B & Hp).
destruct (charge_then_stop P Q x b1 price1) as (d & price & le).
exists d, ck, t2. split; [exact price|]. split; [cbn [snd] in B; lia|]. cbn [fst snd] in Hp. rewrite F1 in Hp. eapply wpost_lines; [discriminate|exact Hp].
- destruct (first false NONE s1 n l cs bs t1 E1 ltac:(discriminate) ltac:(discriminate) Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (b1 & ck & t2 & price1 & B & Hp1).
cbn [fst snd] in Hp1. rewrite F1 in Hp1. cbn [FST fst] in Hp1. pose proof Hp1 as Hp1'.
cbn [wpost halt_view OPTION_MAP] in Hp1'.
destruct Hp1' as (_ & F1' & F2' & F3' & F4' & F5' & Hpre & Hpc & Hs1).
assert (Hci2 : code_installed (pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact (code_installed_isPREFIX _ _ _ _ (conj Hy Hpre)). }
assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) (cs ++ bs ++ [0])).
{ exact (every_is_some_loc_to_pc_prefix n _ _ _ (conj Hev Hpre)). }
rewrite <- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct (second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn [fst snd]; rewrite F2; exact Hci2) Hev2)
as (b2 & ck' & t3 & price2 & B2 & Hp2).
cbn [fst snd] in Hp2. rewrite F2 in Hp2. cbn [FST fst] in Hp2.
destruct (charge_then_next P Q r b1 b2 price1 price2) as (d & price & le).
exists d, (ck + ck'), t3. split; [exact price|]. split; [cbn [snd] in B,B2; unfold spent in *; lia|]. eapply wpost_trans; [exact Hp1|exact Hp2|]. cbn [fst flatten]. rewrite F1, F2. exact Hlen.
Qed.
End WeightedSequence.
End Qz2e44.

Module Qz2e45.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e28 Qz2e37 Qz2e42 Qz2e38.
Import ZArith.
Open Scope N_scope.

Lemma charge_wif_left {a} (W:kinds a) (x y:prog a) P Q (r:option (result a)) b : (is_Skip x && is_Skip y)%bool=false ->
charge P r=Some b -> exists d,charge (if_wrule W x y P Q) r=Some d /\ (Z.of_N (k_cmp W)+b<=d)%Z.
Proof. intros S E. unfold if_wrule. rewrite S. apply charge_left. rewrite charge_pshift,E. reflexivity. Qed.
Lemma charge_wif_right {a} (W:kinds a) (x y:prog a) P Q (r:option (result a)) b : (is_Skip x && is_Skip y)%bool=false ->
charge Q r=Some b -> exists d,charge (if_wrule W x y P Q) r=Some d /\ (Z.of_N (k_cmp W)+b<=d)%Z /\
((is_Skip x || is_Skip y || noret x || noret y)%bool=false -> r=None -> (Z.of_N (k_cmp W)+Z.of_N (k_jump W)+b<=d)%Z).
Proof.
intros S E. unfold if_wrule, ofw. rewrite S.
destruct (is_Skip x || is_Skip y || noret x || noret y)%bool.
- destruct (charge_right (pshift (Z.of_N (k_cmp W)) P) (pshift (Z.of_N (k_cmp W)) Q) r (Z.of_N (k_cmp W)+b)) as (d & D & le);
[rewrite charge_pshift,E; reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct (charge_right (pshift (Z.of_N (k_cmp W)) P) (pshift (Z.of_N (k_cmp W)) (next_plus (Z.of_N (k_jump W)) Q)) r
(Z.of_N (k_cmp W)+match r with None=>Z.of_N (k_jump W)+b | Some _=>b end)) as (d & D & le);
[rewrite charge_pshift,(charge_next_plus _ _ _ _ E); reflexivity|].
exists d. split; [exact D|]. split; [destruct r; lia|intros _ ->; lia].
Qed.

Section WeightedConditional.
Context {a : N} {c ffi_t : Type} (W:kinds a) (R:Z).
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Lemma weigh_jc_taken (t1:labSem.state a c ffi_t) cmp r1 ri L1 L2 w b l0 p :
asm_fetch t1 = SOME (LabAsm (JumpCmp cmp r1 ri (Lab L1 L2)) w b l0) ->
wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME true ->
loc_to_pc L1 L2 (labSem.code t1) = SOME p -> paid (kind_cost W) t1 (upd_pc p t1) (k_cmp W).
Proof.
intros F C L. exact (paid_step (kind_cost W) _ _ _ (step_jumpcmp_taken _ _ _ _ _ _ _ _ _ _ F C L) (N.le_add_r (labSem.clock t1) 1)).
Qed.
Lemma weigh_jc_not_taken (t1:labSem.state a c ffi_t) cmp r1 ri lb w b l0 :
asm_fetch t1 = SOME (LabAsm (JumpCmp cmp r1 ri lb) w b l0) ->
wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME false ->
paid (kind_cost W) t1 (upd_pc (pc t1 + 1) t1) (k_cmp W).
Proof.
intros F C. exact (paid_step (kind_cost W) _ _ _ (step_jumpcmp_not_taken _ _ _ _ _ _ _ _ F C) (N.le_add_r (labSem.clock t1) 1)).
Qed.
Lemma weigh_jump_taken (t1:labSem.state a c ffi_t) L1 L2 w b l0 p :
asm_fetch t1 = SOME (LabAsm (Jump (Lab L1 L2)) w b l0) -> loc_to_pc L1 L2 (labSem.code t1) = SOME p ->
paid (kind_cost W) t1 (upd_pc p t1) (k_jump W).
Proof.
intros F L. exact (paid_step (kind_cost W) _ _ _ (step_jump _ _ _ _ _ _ _ F L) (N.le_add_r (labSem.clock t1) 1)).
Qed.

Lemma weigh_skip_price P p s t1 n cs bs : wcredited (kind_cost W) R P (p,s) -> state_rel s t1 ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) (cs ++ bs ++ [0]) ->
is_Skip p=true -> exists e,p_next P=Some e /\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct (H false None s n 0 cs bs t1 (evaluate_Skip s) ltac:(discriminate) ltac:(discriminate) Hs eq_refl Logic.I Hev)
as (e & ck & t2 & E & le & _). exists e. split; [exact E|]. unfold spent in le. cbn [snd] in le. lia.
Qed.

Theorem wcredited_if P Q cmp r1 ri c1 c2 s : wcredited (kind_cost W) R P (c1,s) -> wcredited (kind_cost W) R Q (c2,s) ->
wcredited (kind_cost W) R (if_wrule W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var r1 s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm ri s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Eb; [|injection He as <- <-; congruence].
assert (Rx : read_reg r1 t1 = x) by (unfold get_var in Ex; exact (sr_regs _ _ _ _ Hs Ex)).
assert (Ry : reg_imm ri t1 = y) by exact (state_rel_get_var_imm _ _ _ _ (conj Hs Ey)).
assert (Ecmp : wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME b) by (rewrite Rx, Ry; exact Eb).
assert (Encmp : wordSem.word_cmp (negate cmp) (read_reg r1 t1) (reg_imm ri t1) = SOME (negb b))
by (rewrite word_cmp_negate, Ecmp; reflexivity).
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [fst flatten] in Hci |- *.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
pose proof (flatten_noret c1 false n l cs bs) as flag1. rewrite F1 in flag1. cbn [FST SND fst snd] in flag1.
pose proof (flatten_noret c2 false n m1 cs bs) as flag2. rewrite F2 in flag2. cbn [FST SND fst snd] in flag2.
pose proof (weigh_skip_price P c1 s t1 n cs bs first Hs Hev) as skip1.
pose proof (weigh_skip_price Q c2 s t1 n cs bs second Hs Hev) as skip2.
assert (IH1 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append xs) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c1, s) = (r, s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge (if_wrule W c1 c2 P Q) r=Some d) /\ (Z.of_N (k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z /\ wpost (kind_cost W) r s2 t1' t2 ck (append xs) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (first false r s2 n l cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca1)
ltac:(cbn [fst]; rewrite F1; exact Hc') Hv') as (e & ck & t2 & price & bound & Hp).
cbn [fst] in Hp. cbn [snd] in bound. rewrite F1 in Hp.
destruct (is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists (Z.of_N (k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct (charge_wif_left W c1 c2 P Q r e both price) as (d & D & le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert (IH2 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append ys) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c2, s) = (r, s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge (if_wrule W c1 c2 P Q) r=Some d) /\ (Z.of_N (k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z /\
((is_Skip c1 || is_Skip c2 || noret c1 || noret c2)%bool=false -> r=None -> (Z.of_N (k_cmp W)+Z.of_N (k_jump W)+Z.of_N ck<=d+R*spent s s2)%Z) /\ wpost (kind_cost W) r s2 t1' t2 ck (append ys) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca2)
ltac:(cbn [fst]; rewrite F2; exact Hc') Hv') as (e & ck & t2 & price & bound & Hp).
cbn [fst] in Hp. cbn [snd] in bound. rewrite F2 in Hp.
destruct (is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists (Z.of_N (k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as [-> _]; discriminate|]. auto. }
destruct (charge_wif_right W c1 c2 P Q r e both price) as (d & D & le & more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y; specialize (more X Y); lia|]. auto. }
clear first second.
destruct (is_Skip c1) eqn:S1, (is_Skip c2) eqn:S2; cbn [andb FST fst] in Hci |- *.
- (* both Skip *)
apply is_Skip_true in S1, S2; subst c1 c2.
destruct b; rewrite evaluate_Skip in He; injection He as <- <-.
all: destruct (skip1 eq_refl) as (e1 & X1 & Y1), (skip2 eq_refl) as (e2 & X2 & Y2).
all: exists (Z.max e1 e2), 0, t1; split; [cbn; rewrite X1, X2; reflexivity|]; split; [unfold spent; lia|]; rewrite append_List; apply wpost_refl; exact Hs.
- (* c1 = Skip *)
apply is_Skip_true in S1; subst c1.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ rewrite evaluate_Skip in He; injection He as <- <-.
destruct (skip1 eq_refl) as (e & X & Y).
destruct (charge_wif_left W (a:=a) Skip c2 P Q None e S2 X) as (d & D & le).
exists d, (k_cmp W + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1). split; [exact D|]. split; [unfold spent; lia|].
eapply wpost_jump.
* eapply weigh_jc_taken; [eassumption|exact Ecmp|]. eassumption.
* apply wpost_refl, state_rel_with_pc, Hs.
* len_tac.
+ destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & Hp).
exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
* eapply weigh_jc_not_taken; [eassumption|exact Ecmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
- (* c2 = Skip *)
apply is_Skip_true in S2; subst c2.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
* eapply weigh_jc_not_taken; [eassumption|exact Encmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
+ rewrite evaluate_Skip in He; injection He as <- <-.
destruct (skip2 eq_refl) as (e & X & Y).
destruct (charge_wif_right W (a:=a) c1 Skip P Q None e ltac:(rewrite S1; reflexivity) X) as (d & D & le & _).
exists d, (k_cmp W + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1). split; [exact D|]. split; [unfold spent; lia|].
eapply wpost_jump.
* eapply weigh_jc_taken; [eassumption|exact Encmp|]. eassumption.
* apply wpost_refl, state_rel_with_pc, Hs.
* len_tac.
- (* neither is Skip *)
pose proof (@no_ret_correct a c ffi_t false c1 n l cs bs) as NR1. rewrite F1 in NR1. cbn [FST SND fst snd] in NR1.
pose proof (@no_ret_correct a c ffi_t false c2 n m1 cs bs) as NR2. rewrite F2 in NR2. cbn [FST SND fst snd] in NR2.
destruct nr1; [|destruct nr2]; cbn [FST fst] in Hci |- *;
rewrite ?append_Append, ?append_List in Hci |- *; rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
ci_split.
+ (* nr1 *) destruct b.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR1 eq_refl s); rewrite He in NR1; discriminate).
destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
-- eapply weigh_jc_not_taken; [eassumption|exact Encmp].
-- apply (wpost_lines _ _ _ _ _ _ (append xs) (append xs ++ Label n m2 0 :: append ys)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & Hp).
exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
-- eapply weigh_jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+ (* nr2 *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
-- eapply weigh_jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR2 eq_refl s); rewrite He in NR2; discriminate).
destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & Hp).
exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
-- eapply weigh_jc_not_taken; [eassumption|exact Ecmp].
-- apply (wpost_lines _ _ _ _ _ _ (append ys) (append ys ++ Label n m2 0 :: append xs)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
+ (* general *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys)) + 1) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
-- eapply weigh_jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & Hp).
destruct r as [r'|].
-- exists d, (k_cmp W + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. eapply wpost_jump.
++ eapply weigh_jc_not_taken; [eassumption|exact Ecmp].
++ apply (wpost_lines _ _ _ _ _ _ (append ys) (append ys ++ LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 ::
Label n m2 0 :: append xs ++ [Label n (m2 + 1) 0])); [discriminate|exact Hp].
++ cbn [pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn [wpost halt_view OPTION_MAP] in Hp'.
destruct Hp' as (_ & _ & _ & _ & _ & _ & Hpre & Hpc & Hs2).
cbn [pc upd_pc set_pc] in Hpc. cbn [labSem.code upd_pc set_pc] in Hpre.
match goal with
| Hj : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n (m2 + 1))) _ _ _),
Hl : loc_to_pc n (m2 + 1) _ = SOME ?E |- _ =>
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre)) as Hj';
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hl Hpre)) as Hl';
exists d, (k_cmp W + (ck + (k_jump W + 0))), (upd_pc E t2)
end.
split; [apply price; reflexivity|]. split; [specialize (more ltac:(rewrite <- flag1, <- flag2; reflexivity) eq_refl); lia|].
set (JT := LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 :: Label n m2 0 ::
append xs ++ [Label n (m2 + 1) 0]).
eapply (wpost_jump _ _ _ _ _ _ _ _ (append ys ++ JT)).
++ eapply weigh_jc_not_taken; [eassumption|exact Ecmp].
++ eapply (wpost_trans _ _ _ _ _ _ _ _ _ (append ys) JT (append ys ++ JT)); [exact Hp| |].
** eapply (wpost_jump _ _ _ _ _ _ _ _ [] JT).
--- eapply weigh_jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply wpost_refl, state_rel_with_pc, Hs2.
--- rewrite Hpc. subst JT. len_tac.
** rewrite LENGTH_FILTER_app. reflexivity.
++ subst JT. cbn [pc upd_pc set_pc]. len_tac.
Qed.


End WeightedConditional.
End Qz2e45.

Module Qz2e46.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1.
Import ZArith.

Import Qz2e24 Qz2e25 Qz2e37 Qz2e38.
Section WeightedLoop.
Context {a : N} {c ffi_t : Type} (W : kinds a).
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

(** The part of fc_post that depends on the outcome only through its view. *)
Lemma wpost_view r r' (s2:stackSem.state a c ffi_t) t1 t2 w (L L':list (line a)) n cs bs cs' bs' :
r<>None -> r'<>None -> halt_view r=halt_view r' ->
OPTION_MAP (fun x=>result_view x n cs bs) r'=OPTION_MAP (fun x=>result_view x n cs' bs') r ->
wpost (kind_cost W) r s2 t1 t2 w L n cs' bs' -> wpost (kind_cost W) r' s2 t1 t2 w L' n cs bs.
Proof.
intros A B C D H. unfold wpost in *. rewrite <- C, D. destruct (halt_view r); [exact H|].
destruct r as [x|]; [|congruence]. exact H.
Qed.

(** Outcomes that start another round cost at most R, with the jump back. *)
Lemma loop_wround R B P (res:option (result a)) d : loop_wrule W R B=Some P ->
cont_loop res=true -> charge B res=Some d -> (d+Z.of_N (k_jump W)<=R)%Z.
Proof.
unfold loop_wrule, ofw. intros rule more E. apply cont_loop_IMP in more.
destruct (p_next B) as [x|] eqn:X, (level (p_continue B) 0) as [y|] eqn:Y; cbn [zmax] in rule;
match type of rule with
| (if (?q<=?R)%Z then _ else _)=_ => destruct (Z.leb_spec q R); [clear rule|discriminate rule]
| _ => idtac end;
destruct more as [->| ->]; cbn [charge] in E; rewrite ?X, ?Y in E; try discriminate E;
injection E as <-; lia.
Qed.

(** Leaving the loop drops one level of breaks and continues. *)
Lemma loop_wexit R B P (res:option (result a)) : loop_wrule W R B=Some P ->
cont_loop res=false -> charge P (exit_loop res)=charge B res.
Proof.
intros rule stop.
assert (E:P=mk_price (level (p_break B) 0) (p_return B) (p_raise B) (p_halt B)
(List.tl (p_break B)) (List.tl (p_continue B)))
by (unfold loop_wrule in rule; cbv zeta in rule;
match type of rule with (if ?q then _ else _)=_ => destruct q end; congruence).
subst P. clear rule. destruct res as [x|]; [|discriminate stop].
destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in stop|-*; try reflexivity.
- destruct (N.eqb_spec k 0) as [->|nz]; [reflexivity|]. exact (Qz2e2c.level_tl _ _ nz).
- apply N.eqb_neq in stop. exact (Qz2e2c.level_tl _ _ stop).
Qed.

(** The jump back takes the clock tick and costs k_jump. *)
Theorem wcredited_loop R B P c1 s :
loop_wrule W R B=Some P -> wcredited (kind_cost W) R B (c1,s) ->
(forall res u, evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 ->
wcredited (kind_cost W) R P (Loop c1,dec_clock u)) -> wcredited (kind_cost W) R P (Loop c1,s).
Proof.
intros rule body_price IH. rename B into inner. fc_intro.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He. unfold STOP in He.
destruct (evaluate (c1, s)) as [res s1] eqn:E1.
cbn [call_args] in Hca.
cbn [flatten] in Hci |- *.
destruct (flatten false c1 n (l + 2) (l :: cs) ((l + 1) :: bs)) as [xs [nr1 m1]] eqn:F1.
cbn [FST fst] in Hci |- *. rewrite ?append_Append, ?append_List in Hci |- *.
rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
assert (Hci_all : True -> code_installed (pc t1) (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) (labSem.code t1)) by (intros _; exact Hci).
ci_split.
match goal with
| H1 : loc_to_pc n l _ = SOME ?P1, H2 : loc_to_pc n (l + 1) _ = SOME ?P2 |- _ =>
rename H1 into Ll; rename H2 into Ll1
end.
assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) ((l :: cs) ++ ((l + 1) :: bs) ++ [0])).
{ unfold is_true in *. rewrite EVERY_Forall in Hev |- *. cbn [app]. constructor; [rewrite Ll; reflexivity|].
apply Forall_app in Hev as [Hc Hbs]. apply Forall_app; split; [exact Hc|].
constructor; [rewrite Ll1; reflexivity|exact Hbs]. }
destruct (body_price false res s1 n (l + 2) (l :: cs) ((l + 1) :: bs) t1 E1
ltac:(intros ->; destruct (cont_loop (SOME Error)) eqn:X; [discriminate X|];
injection He as <- <-; exact (Hr eq_refl))
ltac:(intros ->; cbn [cont_loop exit_loop] in He; injection He as <- <-; exact (Ht eq_refl))
Hs Hca ltac:(cbn [fst]; rewrite F1; ci_at) Hev1) as (d & ck & t2 & price_ok & bound & Hp). cbn [snd] in bound.

cbn [fst] in Hp. rewrite F1 in Hp. cbn [FST fst] in Hp.
match goal with
| H : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n l)) _ _ _) |- _ => rename H into Hjmp
end.
destruct (cont_loop res) eqn:Ecl.
- (* the loop continues *)
assert (J : paid (kind_cost W) t1 t2 ck /\
len_reg t2 = len_reg t1 /\ ptr_reg t2 = ptr_reg t1 /\ len2_reg t2 = len2_reg t1 /\
ptr2_reg t2 = ptr2_reg t1 /\ link_reg t2 = link_reg t1 /\
isPREFIX (labSem.code t1) (labSem.code t2) /\ state_rel s1 t2 /\
asm_fetch_aux (pc t2) (labSem.code t2) = SOME (LabAsm (Jump (Lab n l)) (n2w 0) [] 0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as [->| ->].
- cbn [wpost halt_view OPTION_MAP] in Hp. destruct Hp as (A & B & C & D & E & F & G & Hpc & Hs1).
repeat (split; [assumption|]).
rewrite Hpc. exact (afa_isPREFIX _ _ _ _ (conj Hjmp G)).
- cbn [wpost halt_view OPTION_MAP result_view] in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as (A & B & C & D & E & F & G & Hs1 & Hj). cbn [code_installed is_Label] in Hj.
repeat (split; [assumption|]). exact (proj1 Hj). }
destruct J as (Hev2 & R1 & R2 & R3 & R4 & R5 & Hpre & Hs1 & Hj).
pose proof (sr_clock _ _ Hs1) as Hc2.
destruct (clock s1 =? 0) eqn:Ec0.
+ injection He as <- <-. exfalso; exact (Ht eq_refl).
+ apply N.eqb_neq in Ec0.
specialize (IH res s1 eq_refl Ecl Ec0).
pose proof (loop_wround _ _ _ _ _ rule Ecl price_ok) as cheap.
set (t1' := upd_pc (pc t1) (labSem.dec_clock t2)).
assert (Hs1' : state_rel (dec_clock s1) t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hs1).
assert (Ll' : loc_to_pc n l (labSem.code t2) = SOME (pc t1)) by exact (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll Hpre)).
destruct (IH false r s2 n l cs bs t1' He Hr Ht Hs1'
ltac:(cbn [fst call_args]; subst t1'; cbn [upd_pc set_pc labSem.dec_clock labSem.set_clock
ptr_reg len_reg ptr2_reg len2_reg link_reg]; rewrite R1, R2, R3, R4, R5; exact Hca)
ltac:(cbn [fst flatten]; rewrite F1; cbn [FST fst]; rewrite ?append_Append, ?append_List;
rewrite <- ?app_assoc; cbn [app]; subst t1'; cbn [pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];
exact (code_installed_isPREFIX _ _ _ _ (conj (Hci_all Logic.I) Hpre)))
ltac:(subst t1'; exact (every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev Hpre))))
as (e & ck3 & t3 & paid3 & bound3 & Hp3).
cbn [fst flatten] in Hp3. rewrite F1 in Hp3. cbn [FST fst] in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite <- ?app_assoc in Hp3. cbn [app] in Hp3.
exists e, (ck + k_jump W + ck3), t3. split; [exact paid3|]. split;
[clear - cheap bound bound3 Ec0; cbn [fst snd] in bound3; unfold spent in *;
change (clock (dec_clock s1)) with (clock s1-1) in bound3;
rewrite N2Z.inj_sub in bound3 by lia; rewrite !N2Z.inj_add; change (Z.of_N 1) with 1%Z in bound3; lia|].
apply (wpost_step _ _ _ _ t1' _ _ _ _ (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) _ _ _); [| exact Hp3 | | | | | | |].
* apply (paid_trans _ _ t2 _ _ _ Hev2).
exact (paid_tick (kind_cost W) t2 (inr (Jump (Lab n l))) (upd_pc (pc t1) t2) (step_jump t2 n l (n2w 0) [] 0 _ Hj Ll') eq_refl).
* exact R1.
* exact R2.
* exact R3.
* exact R4.
* exact R5.
* exact Hpre.
* reflexivity.
- (* the loop exits *)
injection He as <- <-.
pose proof (eq_trans (loop_wexit _ _ _ _ rule Ecl) price_ok) as due.
destruct res as [x|]; [|discriminate Ecl].
destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in Ecl, due |- *.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. apply (fun H1 H2 H3 H4 => wpost_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. apply (fun H1 H2 H3 H4 => wpost_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ destruct (k =? 0) eqn:Ek.
* apply N.eqb_eq in Ek; subst k. exists d, ck, t2. split; [exact due|]. split; [exact bound|].
cbn [wpost halt_view OPTION_MAP result_view] in Hp |- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as (A & B & C & D & E & F & G & _ & Hw).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll1 G)) as Ll1'.
destruct (Hw _ Ll1') as [Hw1 Hw2].
post_split; try assumption. split; [|exact Hw2]. rewrite <- Hw1. len_tac.
* exists d, ck, t2. split; [exact due|]. split; [exact bound|]. apply (fun H1 H2 H3 H4 => wpost_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ apply N.eqb_neq in Ecl.
exists d, ck, t2. split; [exact due|]. split; [exact bound|]. apply (fun H1 H2 H3 H4 => wpost_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. apply (fun H1 H2 H3 H4 => wpost_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. apply (fun H1 H2 H3 H4 => wpost_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. apply (fun H1 H2 H3 H4 => wpost_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exfalso; exact (Hr eq_refl).
Qed.

(** The whole loop, from an invariant of its rounds. *)


End WeightedLoop.
End Qz2e46.

Module Qz2e47.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e37 Qz2e38.
Import ZArith.
Open Scope N_scope.

(** Tail calls with a cost for each kind of Lab instruction: the jump into the
    callee costs j, the clock tick of the call pays R. *)
Lemma lower_wcharge {b a} (W:kinds b) R F (r:option (result a)) : bad_fun_return r=false ->
charge (lower_wrule W R F) r=charge (enter_wrule R (k_cmp W) F) r.
Proof.
assert (none : forall x,zmax None x=x) by (intros [x|]; reflexivity).
destruct r as [[]|]; intros E; try discriminate E; try reflexivity; apply none.
Qed.
Lemma enter_charge {a} R j F (r:option (result a)) b : bad_fun_return r=false ->
charge F r=Some b -> charge (enter_wrule R j F) r=Some (Z.of_N j-R+b)%Z.
Proof. destruct r as [[]|]; cbn; try discriminate; intros _ ->; reflexivity. Qed.

Section WeightedTailCalls.
Context {a : N} {c ffi_t : Type} (W:kinds a) (R:Z).
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.



Lemma wcredited_tail_post j F s res s' t1 t1' (L L':list (line a)) n cs bs n' cs' bs' :
bad_fun_return res=false -> clock s<>0 -> paid (kind_cost W) t1 t1' j ->
len_reg t1'=len_reg t1 -> ptr_reg t1'=ptr_reg t1 -> len2_reg t1'=len2_reg t1 ->
ptr2_reg t1'=ptr2_reg t1 -> link_reg t1'=link_reg t1 ->
isPREFIX (labSem.code t1) (labSem.code t1') ->
(exists b X t2, charge F res=Some b /\ (Z.of_N X<=b+R*spent (dec_clock s) s')%Z /\
wpost (kind_cost W) res s' t1' t2 X L' n' cs' bs') ->
exists b X t2, charge (enter_wrule R j F) res=Some b /\ (Z.of_N X<=b+R*spent s s')%Z /\
wpost (kind_cost W) res s' t1 t2 X L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre (b & X & t2 & Ch & bound & Hp).
exists (Z.of_N j-R+b)%Z,(j+X),t2. split; [exact (enter_charge _ _ _ _ _ Hb Ch)|]. split.
{ replace (spent s s') with (1+spent (dec_clock s) s')%Z
by (unfold spent; change (clock (dec_clock s)) with (clock s-1); lia).
rewrite Z.mul_add_distr_l. lia. }
destruct res as [x|]; [|discriminate Hb].
assert (Hv : forall nn cc bb, result_view x nn cc bb = result_view x n' cs' bs')
by (destruct x; try discriminate Hb; reflexivity).
unfold wpost in *. destruct (halt_view (SOME x)) as [res|].
- destruct Hp as [H Hffi]. split; [exact (halted_after _ _ _ _ _ _ _ Hstep H)|exact Hffi].
- cbn [OPTION_MAP] in *. rewrite Hv. destruct Hp as (P & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
post_split; try congruence; try exact Hm.
+ exact (paid_trans _ _ _ _ _ _ Hstep P).
+ exact (isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.
Lemma call_paid s t1 dest prog0 : state_rel s t1 -> find_code dest (regs s) (code s)=Some prog0 ->
asm_fetch_aux (pc t1) (labSem.code t1)=Some (compile_jump dest) ->
exists loc pc0,lookup loc (code s)=Some prog0 /\ loc_to_pc loc 0 (labSem.code t1)=Some pc0 /\
paid (kind_cost W) t1 (upd_pc pc0 (labSem.dec_clock t1)) (jump_cost W dest).
Proof.
intros Hs Hf Hfe. destruct dest as [d|r]; cbn [find_code compile_jump] in Hf, Hfe.
- destruct (sr_code _ _ _ _ Hs Hf) as (_ & pc0 & _ & Hl).
exists d,pc0. split; [exact Hf|]. split; [exact Hl|].
exact (paid_tick _ t1 _ (upd_pc pc0 t1) (step_jump t1 d 0 _ _ _ pc0 Hfe Hl) eq_refl).
- destruct (FLOOKUP (regs s) r) as [[w|loc k]|] eqn:Er; try discriminate Hf.
destruct (k =? 0) eqn:Ek; [|discriminate Hf]. apply N.eqb_eq in Ek; subst k.
destruct (sr_code _ _ _ _ Hs Hf) as (_ & pc0 & _ & Hl).
exists loc,pc0. split; [exact Hf|]. split; [exact Hl|].
exact (paid_tick _ t1 _ (upd_pc pc0 t1) (step_jumpreg t1 r _ _ loc 0 pc0 Hfe (sr_regs _ _ _ _ Hs Er) Hl) eq_refl).
Qed.

Theorem weigh_Call_none dest F s :
(forall p,find_code dest (regs s) (code s)=Some p -> clock s<>0 -> wcredited (kind_cost W) R F (p,dec_clock s)) ->
wcredited (kind_cost W) R (enter_wrule R (jump_cost W dest) F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
replace (negb (bool_decide (@NONE (prog a * (N * N)) = NONE))) with false in He
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (call_paid s t1 dest prog0 Hs Ef ltac:(eassumption))
as (loc & pc0 & El & Hl & Hstep).
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0' & Hcp0 & Hl0). rewrite Hl in Hl0. injection Hl0 as <-.

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
apply (wcredited_tail_post (jump_cost W dest) F s _ _ t1 t1' _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
+ exact Hstep.
+ specialize (IH _ eq_refl Ec0). exact (IH true res s' loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl; reflexivity)).
Qed.

Theorem weigh_RawCall i F s :
(forall x y,lookup i (code s)=Some (Seq x y) -> clock s<>0 -> wcredited (kind_cost W) R F (y,dec_clock s)) ->
wcredited (kind_cost W) R (enter_wrule R (k_jump W) F) (RawCall i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (lookup i (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct prog0 as [| | | | | | p1 body | | | | | | | | | | | | | | | | | | | | | | | | | | | ];
cbn [dest_Seq] in He; try (injection He as <- <-; congruence).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0.
destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).
cbn [call_args] in Hca0. apply Bool.andb_true_iff in Hca0 as [_ Hcab].
cbn [flatten] in Hcp0.
destruct (flatten false p1 i (stack_alloc.next_lab (Seq p1 body) 2) [] []) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false body i m1 [] []) as [ys [nr2 m2]] eqn:F2.
cbn [FST fst] in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite <- ?app_assoc in Hcp0. cbn [app] in Hcp0.
apply code_installed_append_imp in Hcp0 as [_ Hcp0]. cbn [code_installed is_Label] in Hcp0.
destruct Hcp0 as [Hl1 Hcy].

set (P1 := pc0 + LENGTH (FILTER (negb ∘ is_Label) (append xs))).
set (t1' := upd_pc P1 (labSem.dec_clock t1)).
apply (wcredited_tail_post (k_jump W) F s _ _ t1 t1' _ (append ys) _ _ _ i [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
+ exact (paid_tick _ t1 _ (upd_pc P1 t1) (step_jump t1 i 1 _ _ _ P1 ltac:(eassumption) Hl1) eq_refl).
+ specialize (IH _ _ eq_refl Ec0). destruct (IH false res s' i m1 [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hcab
ltac:(cbn [fst]; rewrite F2; exact Hcy)
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)) as (b & X & t2 & Ch & bound & Hp).
cbn [fst] in Hp. rewrite F2 in Hp. exists b,X,t2; auto.
Qed.

Theorem weigh_JumpLower r1 r2 i F s :
(forall p,lookup i (code s)=Some p -> clock s<>0 -> wcredited (kind_cost W) R F (p,dec_clock s)) ->
wcredited (kind_cost W) R (lower_wrule W R F) (JumpLower r1 r2 i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
destruct (FLOOKUP (regs s) r1) as [[x|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) r2) as [[y|]|] eqn:E2; try (injection He as <- <-; congruence).
pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
fl_norm Hci. ci_split.
destruct (asm.word_cmp Lower x y) eqn:Elw.
- cbn [find_code] in He. destruct (lookup i (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0.
+ injection He as <- <-. congruence.
+ apply N.eqb_neq in Ec0.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
rewrite (lower_wcharge W R F res Eb).
apply (wcredited_tail_post (k_cmp W) F s _ _ t1 t1' _ (append (FST (flatten true prog0 i (stack_alloc.next_lab prog0 2) [] []))) _ _ _ i [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
* refine (paid_tick _ t1 _ (upd_pc pc0 t1) (step_jumpcmp_taken t1 Lower r1 (Reg r2) i 0 _ _ _ pc0 ltac:(eassumption) _ Hl0) eq_refl).
cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
* specialize (IH _ eq_refl Ec0). exact (IH true res s' i (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)).
- injection He as <- <-.
exists (Z.of_N (k_cmp W)),(k_cmp W),(inc_pc t1). split; [reflexivity|]. split; [unfold spent; lia|].
cbn [wpost halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ refine (paid_step _ t1 _ (inc_pc t1) (step_jumpcmp_not_taken t1 Lower r1 (Reg r2) _ _ _ _ ltac:(eassumption) _) _); [|cbn; lia].
cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
+ split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), Hs.
Qed.
End WeightedTailCalls.
End Qz2e47.

Module Qz2e48.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e2e Qz2e37 Qz2e38.
Open Scope N_scope.

(** The callee is entered after LocValue and the jump of the call, which
    takes the clock tick. *)
Lemma call_wrule_return {a} (W:kinds a) R dest F Q (r:option (result a)) b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge (call_wrule W R dest F Q None) r=Some e /\ (ofw (k_loc W+jump_cost W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold call_wrule. cbv zeta. rewrite EF. cbn [zshift option_map after].
rewrite charge_pmax, charge_pshift, EQ. apply zmax_right. reflexivity.
Qed.
(** With a handler a normal end of the return code jumps over the handler. *)
Definition wjump_over {a} (W:kinds a) (r:option (result a)) : Z := match r with None=>ofw (k_jump W) | Some _=>0 end.
Lemma call_wrule_return_handled {a} (W:kinds a) R dest F Q K (r:option (result a)) b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge (call_wrule W R dest F Q (Some K)) r=Some e /\ (ofw (k_loc W+jump_cost W dest)-R+b+d+wjump_over W r<=e)%Z.
Proof.
intros EF EQ. unfold call_wrule. cbv zeta. rewrite EF. cbn [zshift option_map after].
assert (EN:charge (next_plus (ofw (k_jump W)) Q) r=Some (wjump_over W r+d)%Z).
{ destruct r as [x|]; [destruct x; cbn [charge next_plus wjump_over p_return p_raise p_halt p_break p_continue] in *; rewrite ?Z.add_0_l; exact EQ|].
cbn [charge next_plus wjump_over p_next] in *. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift, EN.
match goal with |- context [zmax ?u (zmax (zshift ?x (Some ?y)) ?v)] =>
destruct (zmax_left (zshift x (Some y)) v _ eq_refl) as (e & -> & big);
destruct (zmax_right u (Some e) _ eq_refl) as (e' & E' & big') end.
exists e'. split; [exact E'|lia].
Qed.
Lemma call_wrule_raise_handled {a} (W:kinds a) R dest F Q K (r:option (result a)) b d : p_raise F=Some b -> charge K r=Some d ->
exists e,charge (call_wrule W R dest F Q (Some K)) r=Some e /\ (ofw (k_loc W+jump_cost W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold call_wrule. cbv zeta. rewrite EF. cbn [zshift option_map after].
rewrite !charge_pmax, !charge_pshift, EQ.
match goal with |- context [zmax ?u (zmax ?v (zshift ?x (Some d)))] =>
destruct (zmax_right v (zshift x (Some d)) _ eq_refl) as (e & -> & big);
destruct (zmax_right u (Some e) _ eq_refl) as (e' & E' & big') end.
exists e'. split; [exact E'|lia].
Qed.
Lemma call_wrule_raise {a} (W:kinds a) R dest F Q (w:word_loc a) b : p_raise F=Some b ->
exists e,charge (call_wrule W R dest F Q None) (Some (Exception w))=Some e /\ (ofw (k_loc W+jump_cost W dest)-R+b<=e)%Z.
Proof. intros EF. unfold call_wrule. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn [charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma call_wrule_halt {a} (W:kinds a) R dest F Q H (r:option (result a)) b : halt_view r<>None -> charge F r=Some b -> r<>Some TimeOut ->
exists e,charge (call_wrule W R dest F Q H) r=Some e /\ (ofw (k_loc W+jump_cost W dest)-R+b<=e)%Z.
Proof.
intros view EF T. unfold call_wrule. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as [[]|]; try congruence; try (contradiction view; reflexivity);
cbn [charge p_halt] in EF|-*; rewrite EF; reflexivity.
Qed.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Variables (W:kinds a) (R:Z).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

(** The jump of a call takes the clock tick. *)
Lemma paid_call_jump s t1 dest regs0 prog0 :
state_rel s t1 -> (forall r, dest = inr r -> FLOOKUP regs0 r = FLOOKUP (regs s) r) ->
find_code dest regs0 (code s) = SOME prog0 ->
asm_fetch_aux (pc t1) (labSem.code t1) = SOME (compile_jump dest) ->
exists loc pc0, lookup loc (code s) = SOME prog0 /\ loc_to_pc loc 0 (labSem.code t1) = SOME pc0 /\
paid (kind_cost W) t1 (upd_pc pc0 (labSem.dec_clock t1)) (jump_cost W dest).
Proof.
intros Hs Hreg Hf Hfe. destruct dest as [d|r]; cbn [find_code compile_jump] in Hf, Hfe.
- destruct (sr_code _ _ _ _ Hs Hf) as (_ & pc0 & _ & Hl).
exists d, pc0. split; [exact Hf|]. split; [exact Hl|].
exact (paid_tick (kind_cost W) t1 _ _ (step_jump t1 d 0 _ _ _ pc0 Hfe Hl) eq_refl).
- rewrite (Hreg r eq_refl) in Hf.
destruct (FLOOKUP (regs s) r) as [[w|loc k]|] eqn:Er; try discriminate.
destruct (k =? 0) eqn:Ek; [|discriminate]. apply N.eqb_eq in Ek; subst k.
destruct (sr_code _ _ _ _ Hs Hf) as (_ & pc0 & _ & Hl).
exists loc, pc0. split; [exact Hf|]. split; [exact Hl|].
exact (paid_tick (kind_cost W) t1 _ _ (step_jumpreg t1 r _ _ loc 0 pc0 Hfe (sr_regs _ _ _ _ Hs Er) Hl) eq_refl).
Qed.
(** A callee that returns, raises or halts ends its caller too. *)
Lemma wpost_tail cost res s' t1 t1' t2 V X (L L' : list (line a)) n cs bs n' cs' bs' :
bad_fun_return res = false -> paid cost t1 t1' V ->
len_reg t1' = len_reg t1 -> ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 ->
ptr2_reg t1' = ptr2_reg t1 -> link_reg t1' = link_reg t1 -> isPREFIX (labSem.code t1) (labSem.code t1') ->
wpost cost res s' t1' t2 X L' n' cs' bs' -> wpost cost res s' t1 t2 (V+X) L n cs bs.
Proof.
intros Hb Hstep E1 E2 E3 E4 E5 Hpre Hp. destruct res as [x|]; [|discriminate Hb].
assert (Hv : forall nn cc bb, result_view x nn cc bb = result_view x n' cs' bs')
by (destruct x; try discriminate Hb; reflexivity).
unfold wpost in *. destruct (halt_view (SOME x)) as [res|].
- destruct Hp as [Hh Hffi]. split; [exact (halted_after _ _ _ _ _ _ _ Hstep Hh)|exact Hffi].
- cbn [OPTION_MAP] in *. rewrite Hv. destruct Hp as (P & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
post_split; try congruence; try exact Hm.
+ exact (paid_trans _ _ _ _ _ _ Hstep P).
+ exact (isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.

(** A returning call: only the exits of the callee that reach the return code
    or the handler need a price there. *)
Theorem wcredited_returning_call_at ret_handler lr l1 l2 dest handler F Q HK s :
(handler=None <-> HK=None) ->
(forall p, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
wcredited (kind_cost W) R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p u, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (Some (Result (Loc l1 l2)),u) -> wcredited (kind_cost W) R Q (ret_handler,u)) ->
(forall h k1 k2 K, handler = Some (h,(k1,k2)) -> HK=Some K ->
forall p u, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (Some (Exception (Loc k1 k2)),u) -> wcredited (kind_cost W) R K (h,u)) ->
wcredited (kind_cost W) R (call_wrule W R dest F Q HK) (Call (Some (ret_handler,(lr,(l1,l2)))) dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca Hcah].
apply Bool.andb_true_iff in Hca as [Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn [fst flatten] in Hci |- *.
destruct (flatten false ret_handler n l cs bs) as [xs [nr1 m1]] eqn:F1.
assert (Hci_pre : True -> code_installed (pc t1)
([LabAsm (labLang.LocValue (link_reg t1) (Lab l1 l2)) (n2w 0) [] 0; compile_jump dest; Label l1 l2 0]
++ append xs) (labSem.code t1)).
{ intros _. destruct handler as [[p2 [k1 k2]]|].
- destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]]. cbn [FST fst] in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as [Hci _].
exact Hci.
- cbn [FST fst] in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof (Hci_pre Logic.I) as Hcp. cbn [app] in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct (clock s =? 0) eqn:Ec0.
{ injection He as <- <-. congruence. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set (s' := set_var (link_reg t1) (Loc l1 l2) s).
set (ta := inc_pc (upd_reg (link_reg t1) (Loc l1 l2) t1)).
assert (Hsa : state_rel s' ta) by (apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs).
assert (Ef' : find_code dest (regs s') (code s') = SOME prog0).
{ destruct dest as [d|rr]; [exact Ef|]. cbn [find_code] in Ef |- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct (decide (link_reg t1 = rr)) as [E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn [regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct (decide (link_reg t1 = rr)); [contradiction|exact Ef]. }
match goal with Hl : loc_to_pc l1 l2 (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
destruct (paid_call_jump s' ta dest (regs s') prog0 Hsa (fun _ _ => eq_refl) Ef'
ltac:(subst ta; cbn [pc inc_pc set_pc upd_reg labSem.set_regs labSem.code]; eassumption))
as (loc & pc0 & El & Hl0 & Hstep).
assert (Hl0t : loc_to_pc loc 0 (labSem.code t1) = SOME pc0) by exact Hl0.
set (t1' := upd_pc pc0 (labSem.dec_clock ta)).
set (V := k_loc W+jump_cost W dest).
assert (Hpre_sim : paid (kind_cost W) t1 t1' V).
{ apply (paid_trans _ _ ta); [|exact Hstep].
apply (paid_step (kind_cost W) t1 (inr (labLang.LocValue (link_reg t1) (Lab l1 l2))));
[eapply step_locvalue; eassumption|subst ta; cbn; lia]. }
assert (Hs1' : state_rel (dec_clock s') t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hsa).
destruct (sr_code _ _ _ _ Hsa El) as (Hca0 & pc0' & Hcp0 & Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as <-.
destruct (evaluate (prog0, dec_clock s')) as [res sP] eqn:Ep.
assert (total:forall z,spent s z=(1+spent (dec_clock s') sP+spent sP z)%Z) by (intros z; apply spent_call; [exact Ec0|reflexivity]).
assert (HPa : res <> SOME Error -> res <> SOME TimeOut -> exists b ck t2, charge F res=Some b /\ (Z.of_N ck<=b+R*spent (dec_clock s') sP)%Z /\ wpost (kind_cost W) res sP t1' t2 ck
(append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) loc [] []).
{ intros Hre Hrt. specialize (callee _ eq_refl Ec0). fold s' in callee.
exact (callee true res sP loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hre Hrt Hs1'
ltac:(subst t1' ta; exact Hca0) ltac:(subst t1' ta; exact Hcp0)
ltac:(subst t1' ta; cbn; rewrite Hl0t; reflexivity)). }
assert (T : len_reg t1' = len_reg t1 /\ ptr_reg t1' = ptr_reg t1 /\ len2_reg t1' = len2_reg t1 /\
ptr2_reg t1' = ptr2_reg t1 /\ link_reg t1' = link_reg t1 /\ labSem.code t1' = labSem.code t1)
by (subst t1' ta; repeat split).
destruct T as (T1 & T2 & T3 & T4 & T5 & T6).
(* the facts about the handler part of the code *)
assert (Hhd : forall p2 k1 k2 ys nr2 m2, handler = SOME (p2, (k1, k2)) ->
flatten false p2 n m1 cs bs = (ys, (nr2, m2)) ->
asm_fetch_aux (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (labSem.code t1) =
SOME (LabAsm (Jump (Lab n m2)) (n2w 0) [] 0) /\
loc_to_pc k1 k2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1) /\
code_installed (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 -> F2. clear -HciAll F2. rewrite F2 in HciAll. cbn [FST fst] in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite <- ?app_assoc in HciAll. cbn [app] in HciAll.
ci_split. repeat split; assumption. }
change (evaluate (prog0, dec_clock (set_var (link_reg t1) (Loc l1 l2) s))) with (evaluate (prog0, dec_clock s')) in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as [x|]; [|injection He as <- <-; congruence].
destruct x as [w|w|k|k|w| |f|].
- (* Result *)
destruct (negb (bool_decide (w = Loc l1 l2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & HpP). cbn [charge] in chargeP.
cbn [wpost halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hll HpreP)) as HllP.
destruct (HwP _ HllP) as [HpcP HsP].
pose proof (paid_trans _ _ _ _ _ _ Hpre_sim HevP) as HsimP.
specialize (normal _ _ eq_refl Ec0 Ep).
destruct (normal false r s2 n l cs bs tP He Hr Ht HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcar)
ltac:(cbn [fst]; rewrite F1; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (bR & ckR & tR & chargeR & boundR & HpR).
cbn [fst] in HpR. rewrite F1 in HpR. cbn [FST fst] in HpR.
cbn [snd] in boundR. rewrite total.
destruct handler as [[p2 [k1 k2]]|].
+ destruct HK as [K|]; [|discriminate (proj2 same eq_refl)].
destruct (call_wrule_return_handled W R dest F Q K r bP bR chargeP chargeR) as (e & chargeE & big).
destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
cbn [FST fst]. rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
set (TAIL := LabAsm (Jump (Lab n m2)) (n2w 0) [] 0 :: Label k1 k2 0 :: append ys ++ [Label n m2 0]).
destruct r as [r'|].
* exists e, ((V + ckP) + ckR), tR. split; [exact chargeE|]. split; [cbn [wjump_over] in *; unfold ofw in *; fold V in big; lia|].
apply (wpost_step _ _ _ t1 tP _ (V + ckP) _ _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- apply (wpost_lines _ _ _ _ _ _ (append xs)); [discriminate|exact HpR].
-- rewrite <- HpcP. subst TAIL. len_tac.
* pose proof HpR as HpR'. cbn [wpost halt_view OPTION_MAP] in HpR'.
destruct HpR' as (_ & _ & _ & _ & _ & _ & HpreR & HpcR & HsR).
pose proof (isPREFIX_trans' _ _ _ HpreP HpreR) as Hpre1R.
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre1R)) as Hj'.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlm Hpre1R)) as Hlm'.
exists e, ((V + ckP) + (ckR + (k_jump W + 0))),
(upd_pc (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys))) tR). split; [exact chargeE|]. split; [cbn [wjump_over] in *; unfold ofw in *; fold V in big; lia|].
apply (wpost_step _ _ _ t1 tP _ (V + ckP) _ _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- eapply (wpost_trans _ _ _ _ _ _ _ _ _ (append xs) TAIL (append xs ++ TAIL)); [exact HpR| |].
++ eapply (wpost_jump _ _ _ _ _ (k_jump W) _ _ [] TAIL).
** apply (paid_step (kind_cost W) tR (inr (Jump (Lab n m2)))); [|cbn; lia]. eapply step_jump; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
** apply wpost_refl, state_rel_with_pc, HsR.
** rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++ rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite <- HpcP. len_tac.
+ destruct HK as [K|]; [discriminate (proj1 same eq_refl)|].
destruct (call_wrule_return W R dest F Q r bP bR chargeP chargeR) as (e & chargeE & big).
exists e, ((V + ckP) + ckR), tR. split; [exact chargeE|]. split; [cbn [wjump_over] in *; unfold ofw in *; fold V in big; lia|]. cbn [FST fst]. rewrite ?append_Append, ?append_List. cbn [app].
apply (wpost_step _ _ _ t1 tP _ (V + ckP) _ _ (append xs) _ _ _ HsimP HpR); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
- (* Exception *)
destruct handler as [[p2 [k1 k2]]|].
+ destruct (negb (bool_decide (w = Loc k1 k2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & HpP). cbn [charge] in chargeP.
cbn [wpost halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlk HpreP)) as HlkP.
destruct (HwP _ HlkP) as [HpcP HsP].
pose proof (paid_trans _ _ _ _ _ _ Hpre_sim HevP) as HsimP.
cbn [call_args] in Hcah.
destruct HK as [K|]; [|discriminate (proj2 same eq_refl)].
specialize (exceptional p2 k1 k2 K eq_refl eq_refl _ _ eq_refl Ec0 Ep).
destruct (exceptional false r s2 n m1 cs bs tP He Hr Ht HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcah)
ltac:(cbn [fst]; rewrite F2; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (bH & ckH & tH & chargeH & boundH & HpH).
cbn [fst] in HpH. rewrite F2 in HpH. cbn [FST fst] in HpH.
cbn [snd] in boundH. rewrite total.
destruct (call_wrule_raise_handled W R dest F Q K r bP bH chargeP chargeH) as (e & chargeE & big).
exists e, ((V + ckP) + ckH), tH. split; [exact chargeE|]. split; [cbn [wjump_over] in *; unfold ofw in *; fold V in big; lia|]. cbn [FST fst].
rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
apply (wpost_step _ _ _ t1 tP _ (V + ckP) _ _ (append ys) _ _ _ HsimP HpH); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
+ injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & HpP).
destruct HK as [K|]; [discriminate (proj1 same eq_refl)|]. destruct (call_wrule_raise W R dest F Q w bP chargeP) as (e & chargeE & big).
pose proof (wpost_tail (kind_cost W) (Some (Exception w)) sP t1 t1' tP V ckP (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest None) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL) HpP) as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total; unfold spent, ofw in *; fold V in big; lia|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
- injection He as <- <-; congruence.
- injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & HpP).
destruct (call_wrule_halt W R dest F Q HK (Some (stackSem.Halt w)) bP ltac:(discriminate) chargeP ltac:(discriminate)) as (e & chargeE & big).
pose proof (wpost_tail (kind_cost W) (Some (stackSem.Halt w)) sP t1 t1' tP V ckP (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest handler) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL) HpP) as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total; unfold spent, ofw in *; fold V in big; lia|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
- injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & HpP).
destruct (call_wrule_halt W R dest F Q HK (Some (FinalFFI f)) bP ltac:(discriminate) chargeP ltac:(discriminate)) as (e & chargeE & big).
pose proof (wpost_tail (kind_cost W) (Some (FinalFFI f)) sP t1 t1' tP V ckP (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest handler) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL) HpP) as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total; unfold spent, ofw in *; fold V in big; lia|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
Qed.

(** The form that the soundness induction asks for. *)
Theorem wcredited_call_step q lr l1 l2 dest h F Q HK s :
(forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
wcredited (kind_cost W) R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> wcredited (kind_cost W) R Q (q,u)) ->
match h,HK with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> wcredited (kind_cost W) R K (k,u)
| _,_=>False end ->
wcredited (kind_cost W) R (call_wrule W R dest F Q HK) (Call (Some(q,(lr,(l1,l2)))) dest h,s).
Proof.
intros callee normal exceptional. apply wcredited_returning_call_at.
- destruct h as [(k & k1 & k2)|], HK as [K|]; try contradiction exceptional; split; congruence.
- exact callee.
- intros p u E C0 V. exact (normal p _ u E C0 V).
- intros k k1 k2 K -> -> p u E C0 V. exact (exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End Qz2e48.

Module Qz2e49.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5.
Import Qz2e24 Qz2e25 Qz2e2f Qz2e37 Qz2e38.
Import Qz2e29 Qz2e43 Qz2e44 Qz2e45 Qz2e46 Qz2e47 Qz2e48.

Section WeightedState.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t).
Variables (W:kinds a) (R:Z) (T:table).

(** Installed code and the empty compile oracle survive a run. *)
Lemma wcredited_state_step p s r u : evaluate(p,s)=(r,u) -> wcredited_state W R T s -> wcredited_state W R T u.
Proof.
intros E [C O]. destruct (evaluate_code_bitmaps p s r u E) as (k & Eo & Ec & _).
split.
- intros n q L; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (C n q L)|].
apply in_map_iff in M as (x & <- & M); apply In_GENLIST_iff in M as (i & bound & ->).
cbn in L; rewrite O in L; discriminate.
- intro i; rewrite Eo; unfold shift_seq; apply O.
Qed.
(** The body found at a label or through a register is within the price of the target. *)
Lemma wwhole_covered s i p F : wcredited_state W R T s -> lookup i (code s)=Some p -> whole T i=Some F ->
exists C,wcost W R T p=Some C /\ ple C F.
Proof.
intros [K _] L found. destruct (K i p L) as [(C & P & E & W1 & le & _) _].
rewrite found in W1; injection W1 as <-. exists C; auto.
Qed.
Lemma wany_covered s i p F : wcredited_state W R T s -> lookup i (code s)=Some p -> any T=Some F ->
exists C,wcost W R T p=Some C /\ ple C F.
Proof.
intros [K _] L found. destruct (K i p L) as [(C & P & E & W1 & le & up) _].
exists C; split;[exact E|exact (ple_trans _ _ _ le (up F found))].
Qed.
Lemma wraw_covered s i x y F : wcredited_state W R T s -> lookup i (code s)=Some (Seq x y) -> raw T i=Some F ->
exists C,wcost W R T y=Some C /\ ple C F.
Proof. intros [K _] L found. exact (proj2 (K i _ L) x y F eq_refl found). Qed.
Lemma wtarget_covered s (regs:fmap N (word_loc a)) (dest:(N+N)%type) p F : wcredited_state W R T s ->
find_code dest regs (code s)=Some p -> target T dest=Some F -> exists C,wcost W R T p=Some C /\ ple C F.
Proof.
intros K. destruct dest as [i|reg]; cbn [find_code target]; [apply wwhole_covered; exact K|].
destruct (FLOOKUP regs reg) as [[|loc k]|]; try discriminate.
destruct (k=?0); [apply wany_covered; exact K|discriminate].
Qed.
End WeightedState.

Section WeightedInduction.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t).
Variables (W:kinds a) (R:Z) (T:table).
Hypothesis pos : (0<=R)%Z.

Definition compound (p:prog a) : bool := match p with
| Seq _ _ | If _ _ _ _ _ | Loop _ | Call _ _ _ | RawCall _ | JumpLower _ _ _=>true | _=>false end.

Hypothesis leaf : forall p s P, compound p=false -> wcost W R T p=Some P -> wcredited (kind_cost W) R P (p,s).
Hypothesis seq : forall c1 c2 P Q s, wcredited (kind_cost W) R P (c1,s) ->
(forall u,evaluate(c1,s)=(None,u) -> wcredited (kind_cost W) R Q (c2,u)) -> wcredited (kind_cost W) R (pthen P Q) (Seq c1 c2,s).
Hypothesis cond : forall cmp r1 ri c1 c2 P Q s, wcredited (kind_cost W) R P (c1,s) -> wcredited (kind_cost W) R Q (c2,s) ->
wcredited (kind_cost W) R (if_wrule W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop : forall c1 B P s, loop_wrule W R B=Some P -> wcredited (kind_cost W) R B (c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 -> wcredited (kind_cost W) R P (Loop c1,dec_clock u)) ->
wcredited (kind_cost W) R P (Loop c1,s).
Hypothesis tail : forall dest F s,
(forall p,find_code dest (regs s) (code s)=Some p -> clock s<>0 -> wcredited (kind_cost W) R F (p,dec_clock s)) ->
wcredited (kind_cost W) R (enter_wrule R (jump_cost W dest) F) (Call None dest None,s).
Hypothesis rawc : forall dest F s,
(forall x y,lookup dest (code s)=Some (Seq x y) -> clock s<>0 -> wcredited (kind_cost W) R F (y,dec_clock s)) ->
wcredited (kind_cost W) R (enter_wrule R (k_jump W) F) (RawCall dest,s).
Hypothesis lower : forall r1 r2 dest F s,
(forall p,lookup dest (code s)=Some p -> clock s<>0 -> wcredited (kind_cost W) R F (p,dec_clock s)) ->
wcredited (kind_cost W) R (lower_wrule W R F) (JumpLower r1 r2 dest,s).
Hypothesis call : forall q lr l1 l2 dest h F Q H s,
(forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
wcredited (kind_cost W) R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> wcredited (kind_cost W) R Q (q,u)) ->
match h,H with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> wcredited (kind_cost W) R K (k,u)
| _,_=>False end ->
wcredited (kind_cost W) R (call_wrule W R dest F Q H) (Call (Some(q,(lr,(l1,l2)))) dest h,s).

Theorem wcost_sound_from : forall (x:prog a*stackSem.state a c ffi_t) C,
wcost W R T (fst x)=Some C -> wcredited_state W R T (snd x) -> wcredited (kind_cost W) R C x.
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros C E K; cbn [fst snd] in *.
assert (short : forall (q:prog a) (u:stackSem.state a c ffi_t) D, clock u <= clock s -> (psize q < psize p)%nat ->
wcost W R T q=Some D -> wcredited_state W R T u -> wcredited (kind_cost W) R D (q,u)).
{ intros q u D le S. apply (IH (q,u)). destruct (N.eq_dec (clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert (early : forall (q:prog a) (u:stackSem.state a c ffi_t) D F, clock u < clock s ->
wcost W R T q=Some D -> ple D F -> wcredited_state W R T u -> wcredited (kind_cost W) R F (q,u)).
{ intros q u D F lt D' le U. apply (wcredited_mono (kind_cost W) R D F); [exact le|]. apply (IH (q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p; try (apply leaf; [reflexivity|exact E]).
all: cbn [wcost] in E.
- match type of E with context [target T ?d]=>set (dest:=d) in * end.
destruct o as [[q [lr [l1 l2]]]|].
+ apply bind_some in E as (F & EF & E). apply bind_some in E as (Q & EQ & E).
assert (after_call : forall (p:prog a) res (u:stackSem.state a c ffi_t) (q':prog a) D, wcost W R T q'=Some D -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> wcredited (kind_cost W) R D (q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply wcredited_state_step;[exact Ev|exact K]].
pose proof (evaluate_clock _ _ _ _ Ev) as le; cbn [set_var set_regs dec_clock set_clock clock] in le; lia. }
assert (body : forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
wcredited (kind_cost W) R F (p,dec_clock (set_var lr (Loc l1 l2) s))).
{ intros p L nz. destruct (wtarget_covered _ _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early; [cbn [set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as [[h [k1 k2]]|].
* apply bind_some in E as (H & EH & E). injection E as <-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
* injection E as <-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+ destruct o0; [discriminate E|]. apply bind_some in E as (F & EF & E). injection E as <-. apply tail.
intros p L nz. destruct (wtarget_covered _ _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as (P & EP & E). apply bind_some in E as (Q & EQ & E). injection E as <-. apply seq.
+ eapply short; [lia|cbn;lia|exact EP|exact K].
+ intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply wcredited_state_step;eassumption].
- apply bind_some in E as (P & EP & E). apply bind_some in E as (Q & EQ & E). injection E as <-. apply cond;
eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as (B & EB & E). apply (loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof (evaluate_clock _ _ _ _ Ev);cbn [dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change (wcredited_state W R T u); eapply wcredited_state_step;eassumption.
- apply bind_some in E as (F & EF & E). injection E as <-. apply lower.
intros p L nz. destruct (wwhole_covered _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as (F & EF & E). injection E as <-. apply rawc.
intros x y L nz. destruct (wraw_covered _ _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End WeightedInduction.

(** A priced program obeys its price, each Lab instruction counted by its kind. *)
Theorem wcost_sound {a c ffi_t} (W:kinds a) R T : (0<=R)%Z -> forall (x:prog a*stackSem.state a c ffi_t) C,
wcost W R T (fst x)=Some C -> wcredited_state W R T (snd x) -> wcredited (kind_cost W) R C x.
Proof.
intro pos. apply wcost_sound_from.
- intros p s P N E. apply (wcredited_leaf W R T); [exact pos| |exact E].
destruct p; try reflexivity; try discriminate N; discriminate E.
- intros; apply wcredited_seq; assumption.
- intros; apply wcredited_if; assumption.
- intros c1 B P s; apply wcredited_loop.
- intros; apply weigh_Call_none; assumption.
- intros; apply weigh_RawCall; assumption.
- intros; apply weigh_JumpLower; assumption.
- intros; apply wcredited_call_step; assumption.
Qed.
End Qz2e49.

Module Qz2e4a.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz2e24 Qz2e25 Qz2e37 Qz2e38 Qz2e27 Qz2e31 Qz2e41 Qz2e49.
Import ZArith FMapPositive.
Open Scope N_scope.

(** The entry condition on the literal table, in weighted Lab steps.  The run
    may return to any listed function that halts. *)
Definition wentry_ok (R:N) (d:table_data) (start B:N) : bool :=
let top := (Z.of_N B+Z.of_N R)%Z in
match whole (table_of d) start with
| None=>false
| Some P=>(match p_halt P with None=>true | Some h=>(h<=?top)%Z end &&
match p_return P with None=>true | Some b=>
List.forallb (fun x:row=>match p_halt (snd (fst x)) with
None=>true | Some h=>(b+h<=?top)%Z end) (rows d) end)%bool end.

Section WeightedEntry.
Context {a : N} {c ffi_t : Type} (W:kinds a).
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Variable (R:N) (d:table_data).
Lemma wsound p s C : wcredited_state W (Z.of_N R) (table_of d) s ->
wcost W (Z.of_N R) (table_of d) p=Some C -> wcredited (kind_cost W) (Z.of_N R) C (p,s).
Proof. intros K E. exact (wcost_sound W (Z.of_N R) (table_of d) (N2Z.is_nonneg R) (p,s) C E K). Qed.

Lemma weighted_whole i p s : wcredited_state W (Z.of_N R) (table_of d) s -> lookup i (code s)=Some p ->
exists P,whole (table_of d) i=Some P /\ wcredited (kind_cost W) (Z.of_N R) P (p,dec_clock s) /\
wcredited (kind_cost W) (Z.of_N R) P (p,s).
Proof.
intros H L. destruct (proj1 H _ _ L) as [(C & P & E & V & le & _) _]. exists P. split;[exact V|].
split; (eapply wcredited_mono;[exact le|]); apply wsound; [exact H|exact E|exact H|exact E].
Qed.

Theorem weighted_entry_state B start s1 r s2 t1 out :
wcredited_state W (Z.of_N R) (table_of d) s1 -> wentry_ok R d start B=true ->
evaluate(Call None (inl start) None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc start 0 (labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state a c ffi_t,subspt (code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ lab_weight (kind_cost W) (labSem.set_clock ticks t1) <= R*(clock s1-clock s2)+B.
Proof.
intros table side He Hs Hpc finish. assert (Hr:r<>Some Error) by (intros ->;destruct finish as [F|(n & F & _)]; discriminate).
pose proof He as He0.
rewrite evaluate_eqn in He. cbn [evaluate_body find_code] in He.
destruct (lookup start (code s1)) as [prog|] eqn:El; [|injection He as <- <-; congruence].
replace (negb (bool_decide (@NONE (stackLang.prog a * (N * N)) = NONE))) with false in He
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s1 =? 0) eqn:Ec0.
{ injection He as <- <-; destruct finish as [F|(n & F & _)];discriminate. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog, dec_clock s1)) as [res' s'] eqn:Ep.
destruct (bad_fun_return res') eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca & pc0 & Hci & Hl0). rewrite Hpc in Hl0. injection Hl0 as <-.
set (t1' := labSem.set_clock (labSem.clock t1 - 1) t1).
assert (Hs1 : state_rel (dec_clock s1) t1') by exact (state_rel_dec_clock _ _ Hs).
assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc start k (labSem.code t1'))) ([] ++ [] ++ [0]))
by (cbn [EVERY app]; change (labSem.code t1') with (labSem.code t1); rewrite Hpc; reflexivity).
assert (Hto : res'<>Some TimeOut) by (intros ->; destruct finish as [F|(n & F & _)]; discriminate).
destruct (weighted_whole _ _ _ table El) as (P & HP & price & _).
destruct (price true res' s' start (stack_alloc.next_lab prog 2) [] [] t1' Ep Hr Hto Hs1 Hca Hci Hev1)
as (b & X & t2 & Ch & bound & Hp). cbn [fst snd] in bound, Hp.
unfold wentry_ok in side. rewrite HP in side. apply Bool.andb_true_iff in side as [halt_ok return_ok].
assert (Ht1' : forall K, labSem.set_clock (labSem.clock t1' + K) t1' = labSem.set_clock (labSem.clock t1 - 1 + K) t1) by reflexivity.
pose proof (evaluate_clock _ _ _ _ Ep) as C. change (clock s'<=clock s1-1) in C.
unfold spent in bound. change (clock (dec_clock s1)) with (clock s1-1) in bound.
destruct finish as [halt|(n & -> & -> & Hh)].
{ unfold wpost in Hp; rewrite halt in Hp. destruct Hp as [(ck & exec & weigh) trace].
exists (labSem.clock t1-1+ck),t2. rewrite <-Ht1'. split; [exact exec|]. split; [exact trace|].
assert (top : (b<=Z.of_N B+Z.of_N R)%Z).
{ destruct res' as [[]|]; cbn [halt_view] in halt; try discriminate halt; cbn [charge] in Ch;
rewrite Ch in halt_ok; apply Z.leb_le; exact halt_ok. }
clear - bound weigh top C Ec0. nia. }
destruct Hp as (Hev & _ & _ & _ & _ & _ & Hpre & HA & HB).
destruct (evaluate_mono _ _ _ _ He0) as [_ Hsub].
assert (Hck : clock (set_clock (clock s' + 1) s') <> 0) by (cbn; lia).
destruct (Hh (set_clock (clock s' + 1) s') (conj Hsub Hck)) as (tt & Ett & Hfft & Ctt).
rewrite evaluate_eqn in Ett. cbn [evaluate_body find_code] in Ett.
cbn [code set_clock] in Ett.
destruct (lookup n (code s')) as [prog'|] eqn:El'; [|discriminate Ett].
replace (negb (bool_decide (@NONE (stackLang.prog a * (N * N)) = NONE))) with false in Ett
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
cbn [clock set_clock] in Ett.
replace (clock s' + 1 =? 0) with false in Ett by (symmetry; apply N.eqb_neq; lia).
rewrite fix_clock_evaluate in Ett.
change (dec_clock (set_clock (clock s' + 1) s')) with (set_clock (clock s' + 1 - 1) s') in Ett.
replace (clock s' + 1 - 1) with (clock s') in Ett by lia. rewrite sset_clock_same in Ett.
destruct (evaluate (prog', s')) as [r'' s''] eqn:Ep'.
destruct (bad_fun_return r'') eqn:Eb'; [discriminate Ett|]. injection Ett as -> ->.
assert (Hsome : IS_SOME (lookup n (code s'))) by (rewrite El'; reflexivity).
pose proof (HA n Hsome) as Hsome2.
destruct (loc_to_pc n 0 (labSem.code t2)) as [w2|] eqn:Ew2; [|discriminate Hsome2].
destruct (HB w2 eq_refl) as [-> Hs2].
destruct (sr_code _ _ _ _ Hs2 El') as (Hca' & pc0' & Hci' & Hl0'). rewrite Ew2 in Hl0'. injection Hl0' as <-.
assert (Hne0 : SOME (Halt (Word (n2w 0 : word a))) <> SOME Error) by discriminate.
assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) ([] ++ [] ++ [0]))
by (cbn [EVERY app]; rewrite Ew2; reflexivity).
assert (tab' : wcredited_state W (Z.of_N R) (table_of d) s') by (eapply wcredited_state_step;[exact Ep|exact table]).
destruct (weighted_whole _ _ _ tab' El') as (Q & HQ & _ & price').
destruct (price' true _ tt n (stack_alloc.next_lab prog' 2) [] [] t2 Ep' Hne0 ltac:(discriminate) Hs2 Hca' Hci' Hev2)
as (h & Y & t3 & Dh & bound' & Hp'). cbn [fst snd] in bound', Hp'. cbn [charge] in Ch, Dh.
rewrite Ch in return_ok. destruct (whole_listed _ _ _ HQ) as [G M].
pose proof (proj1 (List.forallb_forall _ _) return_ok _ M) as top. cbn [fst snd] in top.
rewrite Dh in top. apply Z.leb_le in top. unfold spent in bound'.
change (clock tt=clock s'+1-1) in Ctt.
assert (same:clock tt=clock s') by lia. rewrite same, Z.sub_diag, Z.mul_0_r, Z.add_0_r in bound'.
cbn [wpost halt_view halt_word_view] in Hp'. destruct Hp' as [stop Hf'].
destruct (halted_after _ _ _ _ _ _ _ Hev stop) as (ck & exec & weigh).
replace (bool_decide ((n2w 0:word a)=n2w 0)) with true in exec by (symmetry;apply bool_decide_spec;reflexivity).
exists (labSem.clock t1-1+ck),t3. rewrite <-Ht1'. split; [exact exec|]. split; [rewrite Hf';exact Hfft|].
clear - bound bound' weigh top C Ec0. nia.
Qed.
(** What a guest instance uses: two computations on the literal table. *)
Theorem weighted_entry_all ds B start s1 r s2 t1 out :
check_wtable W (Z.of_N R) d ds=true -> wentry_ok R d start B=true ->
code s1=fromAList ds -> (forall i,FST(SND(compile_oracle s1 i))=[]) ->
evaluate(Call None (inl start) None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc start 0 (labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state a c ffi_t,subspt (code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ lab_weight (kind_cost W) (labSem.set_clock ticks t1) <= R*(clock s1-clock s2)+B.
Proof.
intros checked side code_ok empty. apply weighted_entry_state; [split; [|exact empty]|exact side].
rewrite code_ok. exact (check_wtable_sound _ _ _ _ checked).
Qed.
End WeightedEntry.

(** The condition computes; the base below is the least one for R=6. *)
End Qz2e4a.

Module Qz2e4b.
Import Base.
Import alist sptree.
Import ZArith.
Import Qz2e24 Qz2e25 Qz2e27 Qz2e38 Qz2e41 Qz2e4a Qz2e39.

Open Scope Z_scope.

(** Prices of the 820 functions of the guest at the rate 1888: native steps,
    by the lengths guest_kinds, beyond 1888 for each Stack clock tick, for a return, an exception and a halt.
    1888 is the least integer rate with a table under these rules.  No function
    calls through a register, so there is no common price for such calls.
    Generated by experiments/ir-back/rate/table.py. *)
Definition guest_wdata : table_data := mk_data [
(0%N,body (Some (-1070009)) (Some (-27691)) (Some (-3364)),None);
(1%N,body None None (Some 4),None);
(2%N,body None None (Some 4),None);
(4%N,body (Some 8) None (Some 11),None);
(5%N,body None (Some 9) None,None);
(6%N,body (Some 16) None None,None);
(64%N,body (Some (-1068314)) (Some (-25996)) (Some (-1669)),None);
(65%N,body (Some (-1066632)) (Some (-24314)) (Some 13),None);
(66%N,body None (Some (-7496)) (Some 12),None);
(67%N,body (Some 24) None None,None);
(68%N,body (Some (-7510)) (Some (-13106)) (Some 7),None);
(69%N,body (Some 5) None None,None);
(70%N,body (Some 7) None None,None);
(71%N,body (Some (-7517)) (Some (-13111)) (Some 7),None);
(72%N,body (Some 5) None None,None);
(73%N,body (Some 7) None None,None);
(74%N,body (Some (-7518)) (Some (-13111)) (Some 7),None);
(75%N,body (Some 5) None None,None);
(76%N,body (Some 7) None None,None);
(77%N,body (Some (-15085)) None None,None);
(78%N,body (Some (-15086)) None None,None);
(79%N,body (Some (-5648)) None None,None);
(80%N,body (Some (-5653)) None None,None);
(81%N,body (Some 14) None None,None);
(82%N,body (Some 30) None None,None);
(83%N,body (Some 14) None None,None);
(84%N,body (Some 38) None None,None);
(85%N,body (Some (-3731)) None None,None);
(86%N,body (Some 12) None None,None);
(87%N,body (Some (-7464)) None (Some 15),None);
(88%N,body (Some 12) None None,None);
(89%N,body (Some (-5583)) None (Some 7),None);
(90%N,body (Some (-22561)) (Some (-15002)) (Some 7),None);
(91%N,body (Some (-5657)) None (Some (-3762)),None);
(92%N,body (Some (-1885)) None None,None);
(93%N,body (Some (-1885)) None None,None);
(94%N,body (Some (-5648)) (Some (-13115)) (Some 7),None);
(95%N,body (Some (-9390)) (Some (-16855)) (Some 13),None);
(96%N,body (Some (-9391)) (Some (-16855)) (Some 13),None);
(97%N,body (Some (-5654)) None None,None);
(98%N,body (Some (-3761)) (Some (-18726)) (Some 7),None);
(99%N,body (Some 4) None None,None);
(100%N,body (Some 1) None None,None);
(101%N,body (Some (-1881)) None None,None);
(102%N,body (Some (-1880)) None None,None);
(103%N,body (Some (-1884)) None None,None);
(104%N,body (Some (-1878)) None (Some 7),None);
(105%N,body (Some (-1876)) None None,Some (body (Some (-1876)) None None));
(106%N,body (Some (-3769)) None None,None);
(107%N,body (Some (-5643)) None None,None);
(108%N,body (Some (-3769)) None None,None);
(109%N,body (Some (-5643)) None None,None);
(110%N,body (Some (-9380)) None (Some 21),None);
(111%N,body (Some 5) None None,None);
(112%N,body (Some 5) None None,Some (body (Some 5) None None));
(113%N,body (Some 5) None None,Some (body (Some 5) None None));
(114%N,body (Some 5) None None,None);
(115%N,body (Some 28) None None,None);
(116%N,body (Some 27) None None,Some (body (Some 27) None None));
(117%N,body (Some 31) None None,Some (body (Some 31) None None));
(118%N,body (Some 35) None None,Some (body (Some 35) None None));
(119%N,body (Some 61) None None,None);
(120%N,body (Some (-5558)) None (Some 7),None);
(121%N,body (Some (-58571)) None (Some 22),None);
(122%N,body (Some (-18817)) None None,None);
(123%N,body (Some (-5653)) None None,None);
(124%N,body (Some 49) None None,None);
(125%N,body (Some 18) None None,Some (body (Some 18) None None));
(126%N,body (Some (-5651)) None None,None);
(127%N,body (Some (-7524)) None (Some 7),None);
(128%N,body (Some (-31868)) None (Some 34),Some (body (Some (-31871)) None (Some 31)));
(129%N,body (Some (-1861)) (Some (-33756)) (Some 7),None);
(130%N,body (Some (-5603)) (Some (-37496)) (Some 13),None);
(131%N,body (Some (-5601)) (Some (-37496)) (Some 13),Some (body (Some (-5604)) (Some (-37499)) (Some 10)));
(132%N,body (Some (-3735)) None None,None);
(133%N,body (Some (-1869)) (Some (-59940)) (Some 7),None);
(134%N,body (Some (-1869)) (Some (-59940)) (Some 7),None);
(135%N,body (Some (-1869)) (Some (-48731)) (Some 7),None);
(136%N,body (Some (-1869)) (Some (-50566)) (Some 7),None);
(137%N,body (Some (-22611)) None None,Some (body (Some (-22611)) None None));
(138%N,body (Some (-28236)) None (Some 7),None);
(139%N,body (Some (-31977)) None (Some 13),None);
(140%N,body (Some (-37597)) None (Some 37),None);
(141%N,body (Some (-1876)) None None,None);
(142%N,body (Some (-1876)) None None,None);
(143%N,body (Some (-3756)) None (Some 7),None);
(144%N,body (Some (-1875)) None (Some 7),None);
(145%N,body (Some (-1878)) None (Some 7),None);
(146%N,body (Some (-15071)) None (Some 7),Some (body (Some (-15074)) None (Some (-7522))));
(147%N,body (Some (-16697)) None (Some 7),None);
(148%N,body (Some (-41367)) None (Some 18),None);
(149%N,body (Some (-22500)) (Some (-16846)) (Some 14),None);
(150%N,body (Some 45) None None,None);
(151%N,body (Some 4581) None (Some 7),None);
(152%N,body (Some (-5648)) None (Some 7),None);
(153%N,body (Some (-71581)) None (Some 21),None);
(154%N,body (Some 7475) None (Some 7),None);
(155%N,body (Some (-33566)) (Some (-16846)) (Some 14),None);
(156%N,body (Some (-5538)) None (Some 7),None);
(157%N,body (Some (-18709)) None (Some 7),None);
(158%N,body (Some (-88324)) None (Some 24),None);
(159%N,body None (Some (-1875)) None,None);
(160%N,body (Some (-15076)) (Some (-13145)) (Some 7),None);
(161%N,body (Some (-5645)) (Some (-7493)) (Some 7),None);
(162%N,body (Some (-13157)) (Some (-11232)) (Some 14),None);
(163%N,body (Some (-5645)) (Some (-7493)) (Some 7),None);
(164%N,body (Some (-5644)) (Some (-16868)) (Some 7),None);
(165%N,body (Some (-16868)) (Some (-24343)) (Some 15),None);
(166%N,body (Some (-13156)) (Some (-11232)) (Some 14),None);
(167%N,body (Some (-5647)) (Some (-18730)) (Some 7),None);
(168%N,body (Some (-1877)) (Some (-26309)) (Some 7),None);
(169%N,body (Some (-26300)) (Some (-22469)) (Some 15),None);
(170%N,body (Some (-18843)) (Some (-7495)) (Some 7),None);
(171%N,body (Some (-18838)) (Some (-13147)) (Some 7),None);
(172%N,body (Some (-5656)) None None,None);
(173%N,body (Some (-5656)) None None,None);
(174%N,body (Some (-1877)) None (Some 7),None);
(175%N,body (Some (-1878)) None (Some 7),None);
(176%N,body (Some (-3762)) None (Some 7),None);
(177%N,body (Some (-1877)) None (Some 7),None);
(178%N,body (Some (-3761)) None (Some (-1877)),None);
(179%N,body (Some (-7531)) None (Some 7),None);
(180%N,body (Some (-3764)) None (Some (-1879)),None);
(181%N,body (Some (-1878)) None (Some 7),None);
(182%N,body (Some (-48749)) (Some (-16841)) (Some 17),None);
(183%N,body (Some (-48781)) (Some (-16846)) (Some 17),None);
(184%N,body (Some (-5656)) None None,None);
(185%N,body (Some (-5653)) None None,None);
(186%N,body (Some (-11275)) None (Some 15),None);
(187%N,body (Some (-11276)) None (Some 15),None);
(188%N,body (Some (-1872)) (Some (-26224)) (Some 7),None);
(189%N,body (Some (-24410)) (Some (-29960)) (Some 16),None);
(190%N,body (Some (-5597)) (Some (-29960)) (Some 15),None);
(191%N,body (Some (-90208)) (Some (-16832)) (Some 25),None);
(192%N,body (Some (-24411)) (Some (-44969)) (Some 20),None);
(193%N,body (Some (-11270)) None (Some 19),None);
(194%N,body (Some (-5646)) None (Some 7),None);
(195%N,body (Some 2) None None,None);
(196%N,body (Some 2) None None,None);
(197%N,body (Some (-1878)) None None,None);
(198%N,body (Some (-16894)) (Some (-16834)) (Some 23),None);
(199%N,body (Some (-120304)) (Some (-16839)) (Some 20),None);
(200%N,body (Some (-120336)) (Some (-16844)) (Some 20),None);
(201%N,body (Some 2) None None,None);
(202%N,body (Some (-7446)) None (Some 13),None);
(203%N,body (Some (-14982)) None (Some 21),None);
(204%N,body (Some (-7496)) None (Some 17),None);
(205%N,body (Some (-11226)) None (Some 26),Some (body (Some (-11229)) None (Some 23)));
(206%N,body (Some (-2386)) None (Some 7),None);
(207%N,body (Some (-2811)) None (Some (-4709)),None);
(208%N,body (Some (-5630)) None (Some 7),None);
(209%N,body (Some (-7507)) None (Some (-1870)),None);
(210%N,body (Some (-7487)) None (Some 21),None);
(211%N,body (Some (-1869)) None (Some 7),None);
(212%N,body (Some (-14966)) None (Some 25),None);
(213%N,body (Some (-9364)) None (Some (-1856)),None);
(214%N,body (Some (-7506)) None (Some (-1869)),None);
(215%N,body (Some (-3741)) (Some (-52438)) (Some (-1865)),None);
(216%N,body (Some (-3741)) (Some (-50603)) (Some (-1865)),None);
(217%N,body (Some (-5630)) (Some (-61797)) (Some 7),None);
(218%N,body (Some (-7502)) (Some (-63669)) (Some (-1865)),None);
(219%N,body (Some (-9359)) None (Some (-1851)),None);
(220%N,body (Some 28) None None,None);
(221%N,body (Some 20) None None,None);
(222%N,body (Some (-3761)) None None,None);
(223%N,body (Some (-7496)) None (Some 23),None);
(224%N,body (Some (-11201)) None (Some 34),None);
(225%N,body (Some (-7494)) None (Some 25),None);
(226%N,body (Some (-41319)) None (Some 26),None);
(227%N,body (Some (-75125)) (Some (-97572)) (Some 42),None);
(228%N,body (Some (-7493)) None (Some 23),None);
(229%N,body (Some (-34160)) None (Some 21),None);
(230%N,body (Some (-7462)) None (Some 7),None);
(231%N,body (Some (-7488)) (Some (-61888)) (Some 28),None);
(232%N,body (Some (-129635)) (Some (-20587)) (Some 15),None);
(233%N,body (Some (-3763)) (Some (-24335)) (Some 7),None);
(234%N,body (Some (-1875)) (Some (-20615)) (Some 7),None);
(235%N,body (Some (-45132)) (Some (-48783)) (Some 18),None);
(236%N,body (Some (-26294)) None (Some 23),None);
(237%N,body (Some (-78954)) (Some (-20587)) (Some 16),None);
(238%N,body (Some (-112736)) (Some (-24323)) (Some 16),None);
(239%N,body (Some (-176606)) (Some (-24312)) (Some 16),None);
(240%N,body (Some (-122192)) (Some (-20585)) (Some 16),None);
(241%N,body (Some (-48903)) (Some (-16838)) (Some 20),None);
(242%N,body (Some (-39539)) (Some (-28085)) (Some 7),None);
(243%N,body (Some (-139044)) (Some (-24313)) (Some 17),None);
(244%N,body (Some (-37656)) None (Some 18),None);
(245%N,body None (Some (-1875)) None,None);
(246%N,body (Some (-1877)) None (Some 6),None);
(247%N,body (Some (-22480)) None (Some 14),None);
(248%N,body (Some (-3762)) (Some (-13155)) (Some 7),None);
(249%N,body (Some (-346896)) (Some (-16896)) (Some 13),None);
(250%N,body (Some (-1878)) (Some (-16930)) (Some 7),None);
(251%N,body (Some (-1876)) (Some (-11266)) (Some 7),None);
(252%N,body (Some (-16931)) (Some (-16855)) (Some 14),None);
(253%N,body (Some (-50357)) (Some (-7497)) (Some 7),None);
(254%N,body (Some (-129589)) (Some (-7495)) (Some 7),None);
(255%N,body (Some (-11268)) (Some (-14998)) (Some 17),None);
(256%N,body (Some (-309304)) (Some (-7496)) (Some 7),Some (body (Some (-309307)) (Some (-7499)) (Some (-1871))));
(257%N,body (Some (-235102)) (Some (-20587)) (Some 15),None);
(258%N,body (Some (-78915)) (Some (-52520)) (Some 15),None);
(259%N,body (Some (-1235131)) (Some (-20585)) (Some 17),None);
(260%N,body (Some (-255813)) (Some (-20587)) (Some 15),None);
(261%N,body (Some (-195583)) (Some (-20587)) (Some 15),None);
(262%N,body (Some (-197465)) (Some (-20587)) (Some 15),None);
(263%N,body (Some (-214412)) (Some (-20587)) (Some 15),None);
(264%N,body (Some (-154182)) (Some (-20587)) (Some 15),None);
(265%N,body (Some (-140859)) (Some (-20574)) (Some 18),None);
(266%N,body (Some (-867678)) (Some (-20587)) (Some 15),None);
(267%N,body (Some (-2313223)) (Some (-20587)) (Some 15),None);
(268%N,body (Some (-30020)) None (Some 19),None);
(269%N,body (Some (-20695)) (Some (-11227)) (Some 18),None);
(270%N,body (Some (-33864)) (Some (-14962)) (Some 16),None);
(271%N,body (Some (-47030)) (Some (-14968)) (Some 13),None);
(272%N,body (Some (-16928)) (Some (-11227)) (Some 18),None);
(273%N,body (Some (-13155)) (Some (-11229)) (Some 17),None);
(274%N,body (Some (-738699)) (Some (-14973)) (Some 13),None);
(275%N,body (Some (-71344)) (Some (-20577)) (Some 18),None);
(276%N,body (Some (-311487)) (Some (-16843)) (Some 16),None);
(277%N,body (Some (-414784)) (Some (-24323)) (Some 15),None);
(278%N,body (Some (-37584)) (Some (-3755)) (Some 7),None);
(279%N,body (Some (-41091)) (Some (-72982)) (Some 17),None);
(280%N,body (Some (-44829)) (Some (-76718)) (Some 17),None);
(281%N,body (Some (-1871)) (Some (-84216)) (Some 7),None);
(282%N,body (Some (-15010)) (Some (-20588)) (Some 18),None);
(283%N,body (Some (-24391)) (Some (-22497)) (Some 20),None);
(284%N,body (Some (-1875)) (Some (-20615)) (Some 7),None);
(285%N,body (Some (-643991)) (Some (-3754)) (Some 7),None);
(286%N,body None (Some (-1875)) None,None);
(287%N,body (Some (-240400)) (Some (-16846)) (Some 14),None);
(288%N,body (Some (-11316)) None None,None);
(289%N,body (Some (-33828)) (Some (-7495)) (Some 7),None);
(290%N,body (Some (-9419)) None None,None);
(291%N,body (Some (-11273)) None (Some 19),None);
(292%N,body (Some (-48906)) (Some (-16839)) (Some 19),None);
(293%N,body (Some (-63797)) (Some (-26230)) (Some 7),None);
(294%N,body (Some (-16899)) None (Some 13),None);
(295%N,body (Some (-11238)) (Some (-16842)) (Some 16),None);
(296%N,body (Some (-11223)) (Some (-16836)) (Some 19),Some (body (Some (-11226)) (Some (-16839)) (Some 16)));
(297%N,body (Some (-11227)) (Some (-16838)) (Some 18),Some (body (Some (-11230)) (Some (-16841)) (Some 15)));
(298%N,body (Some (-30082)) (Some (-16846)) (Some 14),None);
(299%N,body (Some 11) None None,None);
(300%N,body (Some (-13137)) (Some (-11211)) (Some 24),None);
(301%N,body (Some (-20657)) (Some (-14961)) (Some 23),None);
(302%N,body (Some (-5636)) (Some (-22450)) (Some 7),None);
(303%N,body (Some (-9379)) (Some (-26185)) (Some 14),None);
(304%N,body (Some (-20599)) (Some (-33658)) (Some 16),None);
(305%N,body (Some (-11264)) (Some (-41299)) (Some 22),None);
(306%N,body (Some (-5644)) (Some (-11256)) (Some 7),Some (body (Some (-5647)) (Some (-11259)) (Some (-5635))));
(307%N,body (Some (-24465)) (Some (-30077)) (Some 21),None);
(308%N,body (Some (-11243)) (Some (-16840)) (Some 17),Some (body (Some (-11246)) (Some (-16843)) (Some 14)));
(309%N,body (Some (-30023)) (Some (-35620)) (Some 14),None);
(310%N,body (Some (-30080)) (Some (-20614)) (Some 7),None);
(311%N,body (Some (-50683)) (Some (-28088)) (Some 16),None);
(312%N,body (Some (-41338)) (Some (-20569)) (Some 21),None);
(313%N,body (Some (-13131)) (Some (-43070)) (Some 7),None);
(314%N,body (Some (-45100)) (Some (-20566)) (Some 24),None);
(315%N,body (Some (-5640)) (Some (-13121)) (Some 7),None);
(316%N,body (Some (-18842)) (Some (-15032)) (Some 7),None);
(317%N,body (Some (-1878)) (Some (-15035)) (Some 7),None);
(318%N,body (Some (-11292)) (Some (-13132)) (Some 7),None);
(319%N,body (Some (-22510)) (Some (-20603)) (Some 17),None);
(320%N,body (Some (-50733)) (Some (-24349)) (Some 16),None);
(321%N,body (Some (-3754)) (Some (-18717)) (Some 7),None);
(322%N,body (Some (-50705)) (Some (-20652)) (Some 7),None);
(323%N,body (Some (-1882)) None None,None);
(324%N,body (Some (-31895)) (Some (-20593)) (Some 14),None);
(325%N,body (Some (-1877)) (Some (-11268)) (Some 7),None);
(326%N,body (Some (-13186)) None (Some (-5648)),None);
(327%N,body (Some (-1878)) (Some (-15040)) (Some 7),None);
(328%N,body (Some (-1878)) (Some (-11269)) (Some 7),None);
(329%N,body (Some (-1876)) (Some (-15040)) (Some 7),None);
(330%N,body (Some (-1878)) (Some (-18778)) (Some 7),None);
(331%N,body (Some (-20706)) (Some (-26288)) (Some 7),None);
(332%N,body (Some (-52574)) (Some (-24319)) (Some 16),None);
(333%N,body (Some (-140932)) (Some (-14958)) (Some 26),None);
(334%N,body (Some (-71058)) None (Some 26),None);
(335%N,body (Some (-20695)) (Some (-11227)) (Some 18),None);
(336%N,body (Some (-47057)) (Some (-14967)) (Some 13),None);
(337%N,body (Some (-33860)) (Some (-14959)) (Some 17),None);
(338%N,body (Some (-13155)) (Some (-11229)) (Some 17),None);
(339%N,body (Some (-16928)) (Some (-11227)) (Some 18),None);
(340%N,body (Some (-15041)) (Some (-11229)) (Some 17),None);
(341%N,body (Some (-13155)) (Some (-11229)) (Some 17),None);
(342%N,body (Some (-46947)) (Some (-26208)) (Some 15),None);
(343%N,body (Some (-46952)) (Some (-26208)) (Some 15),None);
(344%N,body (Some (-46947)) (Some (-26208)) (Some 15),None);
(345%N,body (Some (-498411)) (Some (-3755)) (Some 7),None);
(346%N,body (Some (-502155)) (Some (-7493)) (Some 13),None);
(347%N,body (Some 2) None None,None);
(348%N,body (Some 6) None None,None);
(349%N,body (Some 2) None None,None);
(350%N,body (Some 6) None None,None);
(351%N,body (Some 4) None None,None);
(352%N,body (Some 6) None None,None);
(353%N,body (Some 6) None None,None);
(354%N,body (Some (-1882)) None None,None);
(355%N,body (Some 2) None None,None);
(356%N,body (Some 3) None None,None);
(357%N,body (Some (-71344)) (Some (-20577)) (Some 18),None);
(358%N,body (Some (-37602)) None (Some 14),None);
(359%N,body (Some (-1881)) None (Some (-5649)),None);
(360%N,body (Some (-5647)) None (Some 7),None);
(361%N,body (Some (-22542)) None (Some 18),None);
(362%N,body (Some (-13145)) None (Some 24),None);
(363%N,body (Some (-135269)) None (Some 19),None);
(364%N,body (Some (-5647)) None (Some 7),None);
(365%N,body (Some (-22542)) (Some (-191487)) (Some 18),None);
(366%N,body (Some (-18767)) None (Some 17),None);
(367%N,body (Some (-322935)) (Some (-39359)) (Some 16),None);
(368%N,body (Some (-324819)) (Some (-41243)) (Some (-1868)),None);
(369%N,body (Some (-92063)) None (Some 17),None);
(370%N,body (Some (-426226)) (Some (-46833)) (Some 17),None);
(371%N,body (Some (-428109)) (Some (-48716)) (Some (-1866)),None);
(372%N,body (Some (-428109)) (Some (-48716)) (Some (-1866)),None);
(373%N,body (Some (-428109)) (Some (-48716)) (Some (-1866)),None);
(374%N,body (Some (-428109)) (Some (-48716)) (Some (-1866)),None);
(375%N,body (Some (-428109)) (Some (-48716)) (Some (-1866)),None);
(376%N,body (Some (-428109)) (Some (-48716)) (Some (-1866)),None);
(377%N,body (Some (-1876)) (Some (-22565)) (Some 7),None);
(378%N,body (Some (-75195)) (Some (-9359)) (Some 35),None);
(379%N,body (Some (-112669)) (Some (-20583)) (Some 16),None);
(380%N,body (Some (-129635)) (Some (-20587)) (Some 15),None);
(381%N,body (Some (-274155)) (Some (-26210)) (Some 15),None);
(382%N,body (Some (-268524)) (Some (-20581)) (Some 16),None);
(383%N,body (Some (-5654)) None None,None);
(384%N,body (Some (-26279)) None (Some 21),None);
(385%N,body (Some (-65810)) (Some (-33776)) (Some 14),None);
(386%N,body (Some (-479906)) (Some (-16839)) (Some 18),None);
(387%N,body (Some (-431168)) (Some (-16846)) (Some 14),None);
(388%N,body (Some (-77003)) (Some (-28136)) (Some 16),None);
(389%N,body (Some (-16900)) (Some (-31909)) (Some 15),None);
(390%N,body (Some 5) None None,None);
(391%N,body (Some (-5647)) (Some (-54350)) (Some 7),None);
(392%N,body (Some (-37646)) None (Some 21),None);
(393%N,body (Some (-11224)) (Some (-16832)) (Some 21),None);
(394%N,body (Some (-14957)) (Some (-20563)) (Some 22),None);
(395%N,body (Some (-30080)) (Some (-16843)) (Some 16),None);
(396%N,body (Some (-28147)) (Some (-48702)) (Some 20),None);
(397%N,body (Some (-139008)) (Some (-20588)) (Some 14),None);
(398%N,body (Some (-144635)) (Some (-24328)) (Some 13),None);
(399%N,body (Some (-150259)) (Some (-28068)) (Some 13),None);
(400%N,body (Some (-16893)) (Some (-63818)) (Some 21),None);
(401%N,body (Some (-165272)) (Some (-31808)) (Some 14),None);
(402%N,body (Some (-11267)) (Some (-37559)) (Some 19),None);
(403%N,body (Some (-165278)) (Some (-31809)) (Some 13),None);
(404%N,body (Some (-45048)) (Some (-48701)) (Some 21),None);
(405%N,body (Some (-52561)) (Some (-52442)) (Some 13),None);
(406%N,body (Some (-45048)) (Some (-48701)) (Some 21),None);
(407%N,body (Some (-52561)) (Some (-52442)) (Some 13),None);
(408%N,body (Some (-11265)) (Some (-140831)) (Some 21),None);
(409%N,body (Some (-16898)) None (Some 14),None);
(410%N,body (Some (-92060)) (Some (-90096)) (Some 15),None);
(411%N,body (Some (-16889)) (Some (-95634)) (Some 22),None);
(412%N,body (Some (-58289)) None (Some 13),None);
(413%N,body (Some (-50675)) (Some (-52441)) (Some 13),None);
(414%N,body (Some (-18778)) (Some (-90012)) (Some 20),None);
(415%N,body (Some (-58186)) (Some (-56181)) (Some 14),None);
(416%N,body (Some (-1877)) None (Some 7),None);
(417%N,body (Some (-50675)) (Some (-52441)) (Some 13),None);
(418%N,body (Some (-50675)) (Some (-52441)) (Some 13),None);
(419%N,body (Some (-80739)) (Some (-31869)) (Some 20),None);
(420%N,body (Some (-163342)) (Some (-52435)) (Some 19),None);
(421%N,body (Some (-16892)) (Some (-60086)) (Some 21),None);
(422%N,body (Some (-105121)) (Some (-56248)) (Some 14),None);
(423%N,body (Some (-93873)) (Some (-35605)) (Some 15),None);
(424%N,body (Some (-208385)) (Some (-63825)) (Some 14),None);
(425%N,body (Some (-28147)) (Some (-48702)) (Some 20),None);
(426%N,body (Some (-69532)) (Some (-67626)) (Some 17),None);
(427%N,body (Some (-394175)) (Some (-56173)) (Some 19),None);
(428%N,body (Some (-191454)) (Some (-56178)) (Some 18),None);
(429%N,body (Some (-187740)) (Some (-56178)) (Some 18),None);
(430%N,body (Some (-187750)) (Some (-56182)) (Some 14),None);
(431%N,body (Some (-304231)) (Some (-16840)) (Some 18),None);
(432%N,body (Some (-5647)) (Some (-59978)) (Some 7),None);
(433%N,body (Some (-52597)) (Some (-63712)) (Some 20),None);
(434%N,body (Some (-3760)) None None,None);
(435%N,body (Some (-22493)) (Some (-16841)) (Some 17),None);
(436%N,body (Some (-22509)) (Some (-16846)) (Some 17),None);
(437%N,body (Some (-3755)) (Some (-18716)) (Some 7),None);
(438%N,body (Some (-168719)) (Some (-20580)) (Some 15),None);
(439%N,body (Some (-16896)) (Some (-35636)) (Some 19),None);
(440%N,body (Some (-5637)) (Some (-28108)) (Some 7),None);
(441%N,body (Some (-48793)) (Some (-39370)) (Some 19),None);
(442%N,body (Some (-48796)) (Some (-39375)) (Some 14),None);
(443%N,body (Some (-30002)) (Some (-39365)) (Some 18),None);
(444%N,body (Some (-30052)) (Some (-39370)) (Some 16),None);
(445%N,body (Some (-30011)) (Some (-39371)) (Some 16),None);
(446%N,body (Some (-20639)) (Some (-39376)) (Some 13),None);
(447%N,body (Some (-16894)) (Some (-71228)) (Some 20),None);
(448%N,body (Some (-22511)) (Some (-76848)) (Some 22),None);
(449%N,body (Some (-46932)) (Some (-86313)) (Some 21),None);
(450%N,body (Some (-65755)) (Some (-110747)) (Some 23),None);
(451%N,body (Some (-5646)) None (Some 7),None);
(452%N,body (Some (-16890)) None (Some 22),None);
(453%N,body (Some (-16893)) None (Some 21),None);
(454%N,body (Some (-11295)) (Some (-101322)) (Some 7),None);
(455%N,body (Some (-71386)) (Some (-82498)) (Some 13),None);
(456%N,body (Some (-3767)) None None,None);
(457%N,body (Some (-1878)) (Some (-24345)) (Some 7),None);
(458%N,body (Some (-26256)) (Some (-20573)) (Some 14),None);
(459%N,body (Some (-324974)) (Some (-35549)) (Some 22),None);
(460%N,body (Some (-86384)) (Some (-28147)) (Some 7),None);
(461%N,body (Some (-22554)) (Some (-22543)) (Some 7),None);
(462%N,body (Some (-1880)) None None,None);
(463%N,body (Some (-1883)) None None,None);
(464%N,body (Some (-1879)) None (Some 7),None);
(465%N,body (Some (-5621)) None (Some 13),None);
(466%N,body (Some (-22378)) None (Some 23),None);
(467%N,body (Some (-18812)) None (Some 14),None);
(468%N,body (Some (-1882)) None None,None);
(469%N,body (Some (-3767)) (Some (-3755)) None,None);
(470%N,body (Some (-3758)) (Some (-3754)) None,None);
(471%N,body (Some (-1871)) (Some (-15036)) (Some 7),None);
(472%N,body (Some (-5600)) None (Some 20),None);
(473%N,body (Some 7) None None,None);
(474%N,body (Some 20) None None,None);
(475%N,body (Some (-3755)) (Some (-3754)) None,None);
(476%N,body (Some (-7517)) (Some (-5635)) (Some 7),None);
(477%N,body (Some (-11257)) (Some (-9372)) (Some 16),None);
(478%N,body (Some (-15027)) (Some (-11256)) (Some 7),None);
(479%N,body (Some (-14934)) None (Some 13),None);
(480%N,body (Some (-7484)) None (Some 25),None);
(481%N,body (Some (-13095)) None (Some 21),None);
(482%N,body (Some (-1878)) (Some (-26260)) (Some 7),None);
(483%N,body (Some (-29981)) (Some (-24347)) (Some 22),None);
(484%N,body (Some (-22597)) None (Some 7),None);
(485%N,body (Some (-35738)) (Some (-16844)) (Some 20),None);
(486%N,body (Some (-1880)) None None,None);
(487%N,body (Some (-30084)) (Some (-16846)) (Some 14),None);
(488%N,body (Some (-30092)) (Some (-16851)) (Some 14),None);
(489%N,body (Some (-185796)) (Some (-24338)) (Some 14),None);
(490%N,body (Some 9) None None,None);
(491%N,body (Some 6) None None,None);
(492%N,body (Some (-3765)) (Some (-3753)) None,None);
(493%N,body (Some (-15012)) None (Some 19),None);
(494%N,body (Some (-28147)) (Some (-48702)) (Some 20),None);
(495%N,body (Some (-20639)) None (Some 13),None);
(496%N,body (Some (-3764)) (Some (-54326)) (Some 7),None);
(497%N,body (Some (-41224)) (Some (-7495)) (Some 13),None);
(498%N,body (Some (-46809)) (Some (-7495)) (Some 13),None);
(499%N,body (Some (-41220)) (Some (-7495)) (Some 13),None);
(500%N,body (Some (-46854)) (Some (-7495)) (Some 13),None);
(501%N,body (Some (-43120)) (Some (-7495)) (Some 13),None);
(502%N,body (Some (-46852)) (Some (-7495)) (Some 13),None);
(503%N,body (Some (-43120)) (Some (-7495)) (Some 13),None);
(504%N,body (Some (-50617)) (Some (-7495)) (Some 13),None);
(505%N,body (Some (-50617)) (Some (-7495)) (Some 13),None);
(506%N,body (Some (-114571)) (Some (-7495)) (Some 13),None);
(507%N,body (Some (-48749)) (Some (-7495)) (Some 13),None);
(508%N,body (Some (-52530)) (Some (-7495)) (Some 13),None);
(509%N,body (Some (-54404)) (Some (-7495)) (Some 13),None);
(510%N,body (Some (-52530)) (Some (-7495)) (Some 13),None);
(511%N,body (Some (-54404)) (Some (-7495)) (Some 13),None);
(512%N,body (Some (-50637)) (Some (-7495)) (Some 13),None);
(513%N,body (Some (-43144)) (Some (-7495)) (Some 13),None);
(514%N,body (Some (-37499)) (Some (-7495)) (Some 13),None);
(515%N,body (Some (-37499)) (Some (-7495)) (Some 13),None);
(516%N,body (Some (-37499)) (Some (-7495)) (Some 13),None);
(517%N,body (Some (-30002)) (Some (-7495)) (Some 13),None);
(518%N,body (Some (-52490)) (Some (-7495)) (Some 13),None);
(519%N,body (Some (-48750)) (Some (-7495)) (Some 13),None);
(520%N,body (Some (-48750)) (Some (-7495)) (Some 13),None);
(521%N,body (Some (-50630)) (Some (-7495)) (Some 13),None);
(522%N,body (Some (-65729)) (Some (-7495)) (Some 13),None);
(523%N,body (Some (-210213)) (Some (-7495)) (Some 13),None);
(524%N,body (Some (-3726)) None (Some 21),None);
(525%N,body (Some (-24392)) (Some (-7495)) (Some 13),None);
(526%N,body (Some (-33739)) (Some (-7495)) (Some 13),None);
(527%N,body (Some (-26244)) (Some (-7494)) (Some 14),None);
(528%N,body (Some (-26244)) (Some (-7494)) (Some 14),None);
(529%N,body (Some (-11241)) (Some (-7494)) (Some 14),None);
(530%N,body (Some (-78507)) (Some (-7495)) (Some 13),None);
(531%N,body (Some (-58073)) (Some (-7495)) (Some 13),None);
(532%N,body (Some (-80663)) (Some (-7495)) (Some 13),None);
(533%N,body (Some (-26244)) (Some (-7494)) (Some 14),None);
(534%N,body (Some (-80551)) (Some (-7495)) (Some 13),None);
(535%N,body (Some (-18747)) (Some (-7495)) (Some 13),None);
(536%N,body (Some (-90163)) (Some (-9377)) (Some 7),None);
(537%N,body (Some (-26265)) (Some (-7491)) (Some 16),None);
(538%N,body (Some 31) None None,None);
(539%N,body (Some (-18726)) (Some (-7491)) (Some 16),None);
(540%N,body (Some (-1874)) None None,None);
(541%N,body (Some (-5645)) (Some (-9410)) None,None);
(542%N,body (Some (-41287)) (Some (-7494)) (Some 14),None);
(543%N,body (Some (-33746)) (Some (-7494)) (Some 14),None);
(544%N,body (Some (-43174)) (Some (-7494)) (Some 14),None);
(545%N,body (Some (-7491)) (Some (-22451)) (Some 17),None);
(546%N,body (Some (-178221)) (Some (-7494)) (Some 14),None);
(547%N,body (Some (-56409)) None (Some 13),None);
(548%N,body (Some (-69544)) (Some (-90099)) (Some 13),None);
(549%N,body (Some (-210185)) (Some (-7495)) (Some 13),None);
(550%N,body (Some (-504894)) (Some (-7494)) (Some 13),None);
(551%N,body (Some (-112479)) (Some (-7495)) (Some 13),None);
(552%N,body (Some (-127465)) (Some (-7494)) (Some 13),None);
(553%N,body (Some (-45064)) (Some (-7494)) (Some 14),None);
(554%N,body (Some (-144343)) (Some (-7495)) (Some 13),None);
(555%N,body (Some (-45063)) (Some (-7494)) (Some 14),None);
(556%N,body (Some (-45064)) (Some (-7494)) (Some 14),None);
(557%N,body (Some (-22500)) (Some (-7494)) (Some 14),None);
(558%N,body (Some (-99522)) (Some (-7495)) (Some 13),None);
(559%N,body (Some (-26243)) (Some (-7494)) (Some 14),None);
(560%N,body (Some (-74944)) (Some (-7492)) (Some 16),None);
(561%N,body (Some (-78679)) (Some (-11224)) (Some 21),None);
(562%N,body (Some (-26244)) (Some (-7494)) (Some 14),None);
(563%N,body (Some (-78680)) (Some (-11225)) (Some 20),None);
(564%N,body (Some (-22499)) (Some (-7494)) (Some 14),None);
(565%N,body (Some (-71315)) (Some (-56181)) (Some 14),None);
(566%N,body (Some (-166841)) (Some (-7495)) (Some 13),None);
(567%N,body (Some (-215532)) (Some (-7495)) (Some 13),None);
(568%N,body (Some (-26244)) (Some (-7494)) (Some 14),None);
(569%N,body (Some (-89975)) (Some (-7495)) (Some 13),None);
(570%N,body (Some (-153740)) (Some (-7495)) (Some 13),None);
(571%N,body (Some (-78810)) (Some (-7494)) (Some 14),None);
(572%N,body (Some 7) None None,None);
(573%N,body (Some (-26248)) (Some (-7494)) (Some 14),None);
(574%N,body (Some (-39392)) (Some (-7495)) (Some 13),None);
(575%N,body (Some (-74829)) (Some (-7494)) (Some 14),None);
(576%N,body (Some (-46897)) (Some (-7495)) (Some 13),None);
(577%N,body (Some (-48812)) (Some (-7494)) (Some 14),None);
(578%N,body (Some (-29991)) (Some (-7494)) (Some 14),None);
(579%N,body (Some (-29991)) (Some (-7494)) (Some 14),None);
(580%N,body (Some (-29991)) (Some (-7494)) (Some 14),None);
(581%N,body (Some (-29991)) (Some (-7494)) (Some 14),None);
(582%N,body (Some (-45070)) (Some (-7494)) (Some 14),None);
(583%N,body (Some (-29991)) (Some (-7494)) (Some 14),None);
(584%N,body (Some (-221538)) (Some (-20587)) (Some 14),None);
(585%N,body (Some (-7496)) (Some (-26235)) (Some 24),None);
(586%N,body (Some (-50552)) (Some (-7494)) (Some 14),None);
(587%N,body None (Some (-7494)) (Some 14),None);
(588%N,body (Some (-699984)) (Some (-7493)) (Some 14),None);
(589%N,body (Some (-7506)) None (Some 15),None);
(590%N,body (Some (-7529)) (Some (-73160)) (Some 7),None);
(591%N,body (Some (-82567)) (Some (-59920)) (Some 15),None);
(592%N,body (Some (-76961)) (Some (-56176)) (Some 17),None);
(593%N,body (Some (-148174)) (Some (-20568)) (Some 26),None);
(594%N,body (Some (-67576)) (Some (-58060)) (Some 7),None);
(595%N,body (Some (-13122)) (Some (-16888)) (Some 7),None);
(596%N,body (Some (-219608)) (Some (-28071)) (Some 21),None);
(597%N,body (Some (-7477)) None (Some 15),None);
(598%N,body (Some (-7527)) (Some (-41288)) (Some 7),None);
(599%N,body (Some (-15032)) (Some (-45024)) (Some 16),None);
(600%N,body (Some (-3760)) (Some (-59967)) (Some 7),None);
(601%N,body (Some (-69382)) (Some (-13116)) (Some 7),None);
(602%N,body (Some (-5650)) (Some (-30039)) (Some 7),None);
(603%N,body (Some (-253375)) (Some (-7516)) (Some 7),None);
(604%N,body (Some 18) None None,None);
(605%N,body (Some (-75082)) (Some (-26185)) (Some 7),None);
(606%N,body (Some (-262797)) (Some (-3754)) (Some 7),None);
(607%N,body (Some (-368079)) (Some (-5637)) (Some 7),None);
(608%N,body (Some (-527471)) (Some (-67563)) (Some 15),None);
(609%N,body (Some 23) None None,None);
(610%N,body (Some (-22498)) (Some (-37407)) (Some 15),None);
(611%N,body (Some (-18777)) None (Some 18),None);
(612%N,body (Some (-37511)) (Some (-20549)) (Some 37),None);
(613%N,body (Some (-1862)) (Some (-22492)) (Some 7),None);
(614%N,body (Some (-169018)) (Some (-20584)) (Some 17),None);
(615%N,body (Some (-270602)) (Some (-20582)) (Some 19),None);
(616%N,body (Some (-91943)) (Some (-3753)) (Some 7),None);
(617%N,body (Some (-420364)) (Some (-7493)) (Some 14),None);
(618%N,body (Some (-504765)) (Some (-7493)) (Some 14),None);
(619%N,body (Some (-22465)) (Some (-20580)) (Some 40),None);
(620%N,body (Some (-22547)) None (Some 18),None);
(621%N,body (Some (-459503)) (Some (-7494)) (Some 14),None);
(622%N,body (Some (-442493)) (Some (-7494)) (Some 14),None);
(623%N,body (Some (-389807)) (Some (-7494)) (Some 14),None);
(624%N,body (Some (-389812)) (Some (-7494)) (Some 14),None);
(625%N,body (Some (-95762)) (Some (-16843)) (Some 17),None);
(626%N,body (Some (-1875)) (Some (-20614)) (Some 7),None);
(627%N,body (Some (-1881)) None None,None);
(628%N,body (Some (-1882)) None None,None);
(629%N,body (Some (-1881)) None None,None);
(630%N,body (Some (-11219)) None (Some 7),None);
(631%N,body (Some (-82614)) None (Some 7),None);
(632%N,body (Some (-1875)) (Some (-20614)) (Some 7),None);
(633%N,body (Some 44) None None,None);
(634%N,body (Some (-52701)) None (Some 27),None);
(635%N,body (Some (-11314)) None None,None);
(636%N,body (Some (-5656)) None None,None);
(637%N,body (Some (-11312)) None None,None);
(638%N,body (Some (-7521)) None (Some 7),None);
(639%N,body (Some (-24422)) None (Some 21),None);
(640%N,body (Some (-5650)) None (Some 7),None);
(641%N,body (Some (-63886)) (Some (-20573)) (Some 21),None);
(642%N,body (Some (-7440)) None (Some 14),None);
(643%N,body (Some (-14980)) None (Some 22),None);
(644%N,body (Some (-11215)) None (Some 32),Some (body (Some (-11218)) None (Some 29)));
(645%N,body (Some (-23021)) None (Some 7),None);
(646%N,body (Some (-23449)) None (Some 7),None);
(647%N,body (Some (-9359)) None (Some (-1851)),None);
(648%N,body (Some 28) None None,None);
(649%N,body (Some 20) None None,None);
(650%N,body (Some (-7495)) None (Some 24),None);
(651%N,body (Some (-11199)) None (Some 35),None);
(652%N,body (Some (-78891)) None (Some 43),None);
(653%N,body (Some (-7492)) None (Some 24),None);
(654%N,body (Some (-137103)) None (Some 22),None);
(655%N,body (Some (-7481)) (Some (-285163)) (Some 35),None);
(656%N,body (Some (-20623)) (Some (-7486)) (Some 22),None);
(657%N,body (Some (-1875)) (Some (-20614)) (Some 7),None);
(658%N,body (Some (-14916)) None (Some 14),None);
(659%N,body (Some (-14980)) None (Some 22),None);
(660%N,body (Some (-7495)) None (Some 18),None);
(661%N,body (Some (-8776)) None (Some 2461),Some (body (Some (-8779)) None (Some 2458)));
(662%N,body (Some (-10638)) None (Some 599),None);
(663%N,body (Some (-10658)) None (Some 579),None);
(664%N,body (Some (-23732)) None (Some 38),None);
(665%N,body (Some (-31989)) None (Some 28),None);
(666%N,body (Some (-87314)) None (Some 634),None);
(667%N,body (Some (-5649)) None (Some 7),None);
(668%N,body (Some (-52615)) (Some (-20583)) (Some 17),None);
(669%N,body (Some (-52617)) (Some (-20585)) (Some 16),None);
(670%N,body (Some (-14384)) (Some (-31861)) (Some 7),None);
(671%N,body (Some (-21895)) (Some (-26205)) (Some 7),None);
(672%N,body (Some (-5647)) None (Some 7),None);
(673%N,body (Some (-5647)) None (Some 7),None);
(674%N,body (Some (-5648)) None (Some 7),None);
(675%N,body (Some (-5647)) None (Some 7),None);
(676%N,body (Some (-7536)) None None,None);
(677%N,body (Some (-7530)) None None,None);
(678%N,body (Some (-18825)) None (Some 17),None);
(679%N,body (Some (-18795)) None (Some 18),None);
(680%N,body (Some (-67639)) None (Some 18),None);
(681%N,body (Some (-9419)) None None,None);
(682%N,body (Some (-456622)) (Some (-20573)) (Some 19),None);
(683%N,body (Some (-31975)) (Some (-50667)) (Some 23),None);
(684%N,body (Some (-176628)) (Some (-20570)) (Some 29),None);
(685%N,body (Some (-191414)) (Some (-20556)) (Some 22),None);
(686%N,body (Some (-24479)) None (Some 18),None);
(687%N,body (Some (-18796)) None (Some 18),None);
(688%N,body (Some (-5648)) None (Some 7),None);
(689%N,body (Some (-5649)) None (Some 7),None);
(690%N,body (Some (-5643)) None (Some 7),None);
(691%N,body (Some (-214196)) (Some (-20586)) (Some 16),None);
(692%N,body (Some (-28182)) (Some (-52502)) (Some 21),None);
(693%N,body (Some (-889987)) (Some (-20584)) (Some 18),None);
(694%N,body (Some (-56365)) (Some (-24348)) (Some 17),None);
(695%N,body (Some (-46979)) None (Some 18),None);
(696%N,body (Some (-107017)) (Some (-200068)) (Some 18),None);
(697%N,body (Some (-26320)) None (Some 26),None);
(698%N,body (Some (-82593)) (Some (-20586)) (Some 16),None);
(699%N,body (Some (-71337)) (Some (-20585)) (Some 16),None);
(700%N,body (Some (-191425)) (Some (-24352)) (Some 16),None);
(701%N,body (Some (-153931)) (Some (-7487)) (Some 21),None);
(702%N,body (Some (-142674)) (Some (-7486)) (Some 22),None);
(703%N,body (Some (-249670)) (Some (-16847)) (Some 22),None);
(704%N,body (Some (-1875)) (Some (-20612)) (Some 7),None);
(705%N,body (Some (-1878)) None None,None);
(706%N,body (Some (-1872)) None None,Some (body (Some (-1872)) None None));
(707%N,body (Some (-3769)) None None,None);
(708%N,body (Some 40) None None,None);
(709%N,body (Some 46) None None,None);
(710%N,body (Some (-9240)) None (Some 14),None);
(711%N,body (Some (-5580)) None (Some 14),None);
(712%N,body (Some (-7487)) None (Some 20),None);
(713%N,body (Some (-11120)) None (Some (-1866)),None);
(714%N,body (Some (-268939)) None (Some 41),Some (body (Some (-268942)) None (Some 38)));
(715%N,body (Some (-270819)) None (Some (-1839)),None);
(716%N,body (Some (-270789)) None (Some (-1809)),None);
(717%N,body (Some (-270819)) None (Some (-1839)),None);
(718%N,body (Some 17) None None,Some (body (Some 17) None None));
(719%N,body (Some (-3749)) None (Some 7),None);
(720%N,body (Some (-7490)) None (Some 20),None);
(721%N,body (Some (-283910)) None (Some 14),None);
(722%N,body (Some (-5600)) None (Some 7),None);
(723%N,body (Some (-274560)) None (Some 14),Some (body (Some (-274563)) None (Some 11)));
(724%N,body (Some (-282037)) None (Some 14),None);
(725%N,body (Some 245) None (Some 7),None);
(726%N,body (Some (-55953)) None (Some 22),None);
(727%N,body (Some (-11274)) None (Some 18),None);
(728%N,body (Some (-353070)) None (Some 23),None);
(729%N,body (Some (-18826)) None (Some 15),None);
(730%N,body (Some (-18827)) None (Some 15),None);
(731%N,body (Some 57) None None,None);
(732%N,body (Some (-1860)) None None,None);
(733%N,body (Some (-7480)) None (Some 30),None);
(734%N,body (Some (-25880)) None (Some 60),None);
(735%N,body (Some (-18560)) None (Some 60),None);
(736%N,body (Some (-22405)) None (Some 35),None);
(737%N,body (Some (-27765)) None (Some (-1825)),None);
(738%N,body (Some (-11187)) None (Some 35),None);
(739%N,body (Some (-871674)) None (Some 68),None);
(740%N,body (Some (-580522)) None (Some 41),None);
(741%N,body (Some (-22237)) None (Some 41),None);
(742%N,body (Some (-545289)) None (Some 47),None);
(743%N,body (Some (-1406225)) None (Some 41),None);
(744%N,body (Some (-84460)) (Some (-20584)) (Some 18),None);
(745%N,body (Some (-280164)) None (Some 28),None);
(746%N,body (Some (-18826)) None (Some 15),None);
(747%N,body (Some (-18827)) None (Some 15),None);
(748%N,body (Some (-48833)) None (Some 15),None);
(749%N,body (Some (-88864)) None (Some 17),None);
(750%N,body (Some (-66904)) None (Some 17),None);
(751%N,body (Some (-78445)) None (Some 16),None);
(752%N,body (Some (-8127175)) (Some (-20583)) (Some 17),None);
(753%N,body (Some (-112425)) (Some (-20585)) (Some 16),None);
(754%N,body (Some (-11264352)) (Some (-20585)) (Some 16),None);
(755%N,body (Some (-18826)) None (Some 15),None);
(756%N,body (Some (-75149)) None (Some 15),None);
(757%N,body (Some (-107019)) (Some (-20587)) (Some 15),None);
(758%N,body (Some (-24946755)) (Some (-20583)) (Some 17),None);
(759%N,body (Some (-24948640)) (Some (-22468)) (Some (-1868)),None);
(760%N,body (Some (-104757)) None (Some 16),None);
(761%N,body (Some (-44079505)) (Some (-20585)) (Some 16),None);
(762%N,body (Some (-4466659)) None (Some 16),None);
(763%N,body (Some (-159672)) (Some (-20586)) (Some 16),None);
(764%N,body (Some (-271918)) (Some (-24324)) (Some 15),None);
(765%N,body (Some (-317771308)) (Some (-20584)) (Some 16),None);
(766%N,body (Some 100) None None,None);
(767%N,body (Some (-3757)) None None,None);
(768%N,body (Some (-18826)) None (Some 15),None);
(769%N,body (Some (-14953)) None (Some 24),None);
(770%N,body (Some (-3190310)) None (Some 53),None);
(771%N,body (Some (-30058)) None (Some 32),None);
(772%N,body (Some (-84421)) (Some (-20584)) (Some 18),None);
(773%N,body (Some (-838539)) None (Some 30),None);
(774%N,body (Some (-838487)) None (Some 26),Some (body (Some (-838490)) None (Some 23)));
(775%N,body (Some (-16896)) None (Some 16),None);
(776%N,body (Some (-1574647)) (Some (-20585)) (Some 16),None);
(777%N,body (Some (-114397)) (Some (-20586)) (Some 15),Some (body (Some (-114400)) (Some (-20589)) (Some 12)));
(778%N,body (Some (-29949)) None (Some 15),None);
(779%N,body (Some (-3745)) None None,None);
(780%N,body (Some (-18826)) None (Some 15),None);
(781%N,body (Some (-29916)) None (Some 7),None);
(782%N,body (Some (-8973783)) (Some (-20585)) (Some 16),None);
(783%N,body (Some (-31939)) (Some (-43113)) (Some 18),None);
(784%N,body (Some (-80646)) (Some (-20584)) (Some 18),None);
(785%N,body (Some (-46935)) (Some (-20585)) (Some 16),None);
(786%N,body (Some (-2114787)) (Some (-20586)) (Some 16),Some (body (Some (-2114790)) (Some (-20589)) (Some 13)));
(787%N,body (Some (-16896)) (Some (-123834)) (Some 16),None);
(788%N,body (Some (-1496671)) (Some (-20585)) (Some 16),None);
(789%N,body (Some (-110610)) (Some (-20586)) (Some 15),None);
(790%N,body (Some (-7998271)) (Some (-20585)) (Some 16),None);
(791%N,body (Some (-11470557)) (Some (-20583)) (Some 18),None);
(792%N,body (Some (-26108659)) (Some (-20574)) (Some 28),None);
(793%N,body (Some (-271852)) (Some (-20574)) (Some 28),None);
(794%N,body (Some (-9378)) (Some (-43123)) (Some 18),None);
(795%N,body (Some (-1664034)) None (Some 26),None);
(796%N,body (Some (-5856067)) None (Some 67),None);
(797%N,body (Some (-5595)) None (Some 7),None);
(798%N,body (Some (-1697410)) (Some (-20585)) (Some 16),None);
(799%N,body (Some (-7667849)) (Some (-20571)) (Some 21),None);
(800%N,body (Some (-3665023)) (Some (-20584)) (Some 17),None);
(801%N,body (Some (-18795603)) (Some (-20585)) (Some 16),None);
(802%N,body (Some (-80767)) (Some (-20583)) (Some 19),None);
(803%N,body (Some (-6249905)) (Some (-20586)) (Some 16),None);
(804%N,body (Some (-25156121)) (Some (-20585)) (Some 16),None);
(805%N,body (Some (-1871)) (Some (-24347)) (Some 7),None);
(806%N,body (Some (-11263)) (Some (-31852)) (Some 7),None);
(807%N,body (Some (-26287)) None (Some 17),None);
(808%N,body (Some (-318548224)) (Some (-20584)) (Some 18),None);
(809%N,body (Some (-5617)) (Some (-24351)) (Some 14),None);
(810%N,body (Some (-56274)) (Some (-20586)) (Some 16),None);
(811%N,body (Some (-67517)) (Some (-20585)) (Some 17),None);
(812%N,body (Some (-56274)) (Some (-20586)) (Some 16),None);
(813%N,body (Some (-67517)) (Some (-20585)) (Some 17),None);
(814%N,body (Some (-146415)) (Some (-20585)) (Some 17),None);
(815%N,body (Some (-46889)) (Some (-20586)) (Some 16),None);
(816%N,body (Some (-50654)) (Some (-20586)) (Some 16),None);
(817%N,body (Some (-127842)) (Some (-20586)) (Some 16),None);
(818%N,body (Some (-1875)) (Some (-29979)) (Some 7),None);
(819%N,body (Some (-1882)) None None,None);
(820%N,body (Some (-1882)) None None,None);
(821%N,body (Some (-86305)) (Some (-3750)) (Some 7),None);
(822%N,body (Some (-125729)) (Some (-3750)) (Some 7),None);
(823%N,body (Some (-86305)) (Some (-3750)) (Some 7),None);
(824%N,body (Some (-125729)) (Some (-3750)) (Some 7),None);
(825%N,body (Some (-189605)) (Some (-3750)) (Some 7),None);
(826%N,body (Some (-76919)) (Some (-3750)) (Some 7),None);
(827%N,body (Some (-80684)) (Some (-3750)) (Some 7),None);
(828%N,body (Some (-157872)) (Some (-3750)) (Some 7),None);
(829%N,body (Some (-11276)) None (Some 16),None);
(830%N,body (Some (-16846)) (Some (-16849)) (Some 22),None);
(831%N,body (Some (-103432)) (Some (-16852)) (Some 22),None);
(832%N,body (Some (-138996)) (Some (-7486)) (Some 22),None);
(833%N,body (Some (-133296)) (Some (-16852)) (Some 22),None);
(834%N,body (Some (-129598)) (Some (-3750)) (Some 7),None);
(835%N,body (Some (-56440)) None (Some 19),None);
(836%N,body (Some (-248218)) (Some (-54532)) (Some 27),None);
(837%N,body (Some (-33789)) (Some (-13109)) (Some 7),None);
(838%N,body (Some (-116453)) (Some (-20583)) (Some 17),None);
(839%N,body (Some (-24477)) (Some (-46901)) (Some 19),None);
(840%N,body (Some (-33833)) None (Some 19),None);
(841%N,body (Some (-5653)) None None,None);
(842%N,body (Some (-43224)) None (Some 7),None);
(843%N,body (Some (-163442)) (Some (-26240)) (Some 19),None);
(844%N,body (Some (-24281)) None (Some 45),None);
(845%N,body (Some (-73101)) (Some (-16842)) (Some 17),None);
(846%N,body (Some (-16901)) (Some (-16842)) (Some 17),None);
(847%N,body (Some (-99705)) (Some (-20576)) (Some 17),None);
(848%N,body (Some (-362621)) (Some (-3755)) (Some 7),None);
(849%N,body (Some (-16897)) (Some (-50600)) (Some 15),None);
(850%N,body (Some (-251699)) (Some (-20572)) (Some 21),None);
(851%N,body (Some (-22386)) None (Some 17),None);
(852%N,body (Some (-375981)) (Some (-16845)) (Some 15),None);
(853%N,body (Some (-356529)) (Some (-24320)) (Some 16),None);
(854%N,body (Some (-929275)) (Some (-16839)) (Some 21),None);
(855%N,body (Some (-1882)) None None,None);
(856%N,body (Some (-1882)) None None,None);
(857%N,body (Some (-66069)) None (Some 21),None);
(858%N,body (Some (-7524)) (Some (-14978)) (Some 7),None);
(859%N,body (Some (-30082)) (Some (-16845)) (Some 15),None);
(860%N,body (Some (-860962)) (Some (-20582)) (Some 17),None);
(861%N,body (Some (-1393482)) (Some (-20584)) (Some 15),None);
(862%N,body (Some (-240698)) (Some (-9358)) (Some 40),None);
(863%N,body (Some (-3302746)) (Some (-20582)) (Some 16),None);
(864%N,body (Some (-13130)) (Some (-20593)) (Some 15),None);
(865%N,body (Some (-515700)) (Some (-20584)) (Some 15),None);
(866%N,body (Some (-30053)) (Some (-16838)) (Some 19),None);
(867%N,body (Some (-5624650)) (Some (-16833)) (Some 25),None);
(868%N,body (Some (-9566495)) (Some (-16838)) (Some 22),None);
(869%N,body (Some (-12334768)) (Some (-7487)) (Some 20),None);
(870%N,body (Some (-12338510)) (Some (-11224)) (Some 14),None);
(871%N,body (Some (-12342252)) (Some (-14961)) (Some 14),None);
(872%N,body (Some (-12345994)) (Some (-18698)) (Some 14),None);
(873%N,body (Some (-12349736)) (Some (-22435)) (Some 14),None);
(874%N,body (Some (-12353478)) (Some (-26172)) (Some 14),None);
(875%N,body (Some (-12357220)) (Some (-29909)) (Some 14),None);
(876%N,body (Some (-12360962)) (Some (-33646)) (Some 14),None);
(877%N,body (Some (-41158)) (Some (-37381)) (Some 16),None)
] None.

Theorem guest_wtable_checked : check_wtable guest_kinds (Z.of_N 1888) guest_wdata StackNames.renamed=true.
Proof. vm_compute; reflexivity. Qed.
(** 0 is the least base; the condition leaves 5252 to spare. *)
Theorem guest_wentry_checked : wentry_ok 1888 guest_wdata 0 0=true.
Proof. vm_compute; reflexivity. Qed.
End Qz2e4b.

Module Qz2e4c.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.

Import Qz20a.

Import Qz22a.


Import Qz2e27 Qz2e37 Qz2e38 Qz2e39 Qz2e41 Qz2e4a Qz2e4b.
Import ZArith.
Open Scope N_scope.
Local Opaque StackNames.renamed.

(** Stack to Lab in one count: the weight of the Lab run is at most R for
    each Stack clock tick and B more.  The analogue of flatten_entry_rate. *)
Definition weighted_entry_rate (c F:Type) (cost:work 64->N) (R B:N) : Prop :=
forall (s1:stackSem.state 64 c F) r s2 t1 out,
code s1=fromAList StackNames.renamed ->
(forall i,FST(SND(compile_oracle s1 i))=[]) -> evaluate(Call None (inl 0) None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc 0 0 (labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c F,subspt (code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ lab_weight cost (labSem.set_clock ticks t1)<=R*(clock s1-clock s2)+B.

Theorem guest_weighted_entry_table {c F} W R d B :
check_wtable W (Z.of_N R) d StackNames.renamed=true -> wentry_ok R d 0 B=true ->
weighted_entry_rate c F (kind_cost W) R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact (weighted_entry_all W R d StackNames.renamed B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.

(** The guest: 1888 native steps for each Stack clock tick, none more. *)
Theorem guest_weighted_entry_tight {c F} : weighted_entry_rate c F (kind_cost guest_kinds) 1888 0.
Proof. exact (guest_weighted_entry_table guest_kinds 1888 guest_wdata 0 guest_wtable_checked guest_wentry_checked). Qed.

Theorem stack_to_lab_at_weight {c F} cost R B (s:stackSem.state 64 c F) (t:labSem.state 64 c F) limit out :
weighted_entry_rate c F cost R B ->
code s=fromAList StackNames.renamed -> (forall i,FST(SND(compile_oracle s i))=[]) ->
state_rel s t -> loc_to_pc 0 0 (labSem.code t)=Some(pc t) ->
(exists fuel wr v,fuel<=limit /\ evaluate(Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ word_outcome wr out) ->
exists ticks u, labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\
lab_weight cost (labSem.set_clock ticks t)<=R*limit+B.
Proof.
intros rate cod empty related start (fuel & wr & v & bound & exec & result).
destruct (rate (set_clock fuel s) _ v (labSem.set_clock fuel t) out cod empty exec
(state_rel_with_clock fuel s t related) start (word_flatten_finish (set_clock fuel s) wr out cod result))
as (ticks & u & run & trace & total).
exists ticks,u. split;[exact run|].
change (lab_weight cost (labSem.set_clock ticks t)<=R*(fuel-clock v)+B) in total.
eapply N.le_trans;[exact total|]. apply N.add_le_mono_r,N.mul_le_mono_l. clear -bound. lia.
Qed.
End Qz2e4c.

Module Qz2e4d.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz1f7 Qz1f5 Qz1f4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz227 Qz205 Qz206 Qz207 Qz20a.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qz228 Qz229 Qzf9 Qzf8 Qze9 Qz22 Qz1f Qz20c Qz22d.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import Qz1de.
Import GasLimit.
Import SourceSemantics Observations.
Import Qz2e23 Qz2e33.

Import Qz2e34 Qz2e37 Qz2e38 Qz2e39 Qz2e3a Qz2e3b Qz2e40 Qz2e4c.

(** A weighted Stack to Lab rate is a native rate; the uniform width 7 and
    the last dispatch are gone. *)
Theorem weighted_native_rate cost R B : guest_covered cost=true ->
weighted_entry_rate lab_to_target.config HostMemory cost R B -> native_rate R B.
Proof.
intros checked rate input ms out fuel Rel (wr & v & run & outcome).
destruct (stack_to_lab_at_weight cost R B (named_start input ms) (guest_lab_start input ms) fuel out rate eq_refl (fun _=>eq_refl)
(named_start_related input ms) (named_entry_location input ms)
(ex_intro _ fuel (ex_intro _ wr (ex_intro _ v (conj (N.le_refl _) (conj run outcome))))))
as (ticks & u & exec & total).
exact (native_halts_mono input ms _ _ total (weighted_run_halts cost input ms ticks out u checked Rel exec)).
Qed.

Theorem guest_native_rate : native_rate 1888 0.
Proof. exact (weighted_native_rate (kind_cost guest_kinds) 1888 0 guest_kinds_cover guest_weighted_entry_tight). Qed.

(** Any bound on the Stack clock of the renamed program gives a certificate. *)
End Qz2e4d.

Module Qz2e4e.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz1f7 Qz1f5 Qz1f4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz227 Qz205 Qz206 Qz207 Qz20a.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qz228 Qz229 Qzf9 Qzf8 Qze9 Qz22 Qz1f Qz20c Qz22d.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import Qz1de.
Import GasLimit.
Import SourceSemantics Observations.
Import Qz2e20.

Import Qz2e23 Qz2e32 Qz2e33 Qz2e34 Qz2e35.

Import Qz2e36 Qz2e4d.

(** The certificates of IRBackCertificate with 1888 native steps for each
    Stack clock tick in place of 7*1845. *)
Definition weighted_word_score n := native_score word_factor 1888 0 n.


Theorem optimized_word_certificate_weighted n : word_inputs n ->
Certificate (with_budget baselineSubmission (weighted_word_score n)) (finite (weighted_word_score n)).
Proof. exact (optimized_word_certificate_native word_factor 1888 0 n word_renamed_runs guest_native_rate). Qed.
End Qz2e4e.

Module Qz2e4f.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qz203 Qz204 Qz1d Qz1f Qz22.
Import Qz205.
Local Opaque structured simplified guestAst sourceDeclarations.

(** A bound C on the whole source clock of the entry call, in place of the
    fixed form source_overhead+n of input_entry_budget. *)
Definition input_clock_budget input out C := forall ctxt s0 k res t,
decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst=Some s0 ->
evaluate(entry_call,set_clock k s0)=(res,t) -> source_outcome res out -> k<=C+clock t.

Theorem structured_run_at_clock input out events cap :
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists c0 res ct, evaluate_decls (set_structs [] (sourceInitialState input)) structured=Some c0 /\
evaluate (entry_call,set_clock cap c0)=(res,ct) /\
source_outcome res out /\ events=io_events (ffi ct).
Proof.
intros price original. destruct (Qz1d.source_run_of_terminating_cost input out events cap original price)
as (ctx & s0 & r & t & C & D & E & O & obs). rewrite guest_ast_structs_empty in C; injection C as <-.
destruct (structured_entry input s0 _ _ _ D E ltac:(intros ->; exact O)) as (c0 & ct & decls & run & clk & same).
exists c0,r,ct; repeat split; try assumption; now rewrite same.
Qed.
Theorem globals_run_at_clock input mem ls out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists ctx s r t,
decs_stcnames [] FrontendGlobals.globals=Some ctx /\
evaluate_decls (set_structs ctx (lowered_initial input mem ls)) FrontendGlobals.globals=Some s /\
evaluate (entry_call,set_clock (SUC cap) s)=(r,t) /\ source_outcome r out /\ events=io_events (ffi t).
Proof.
intros M price src. destruct (structured_run_at_clock input out events cap price src) as (c0 & r & ct & D & E & O & obs).
pose proof (guest_globals_observe input mem ls cap M ltac:(rewrite src; discriminate)) as walk.
assert (priced : observe_decls cap (sourceInitialState input) (strlit "main") structured = Some (r,events)).
{ unfold observe_decls; rewrite structured_context,D. unfold observe_clock; change (TailCall (strlit "main") []) with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct (extract_clocked_run _ _ _ _ _ _ priced) as (ctx & s & t & C & A & R & same).
exists ctx,s,r,t; repeat split; try assumption; symmetry; exact same.
Qed.
End Qz2e4f.

Module Qz2e50.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qz203 Qz204 Qz1d Qz1f Qz22.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qz205.
Import Qz206 Qz2e4f.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Theorem crep_run_at_clock input mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists res u, crepSem.evaluate (crepLang.Call None (strlit "main") [],
crepSem.set_clock (SUC cap) (guest_crep_initial input mem))=(res,u) /\
crep_outcome res out /\ events=io_events (crepSem.ffi u).
Proof.
intros M price src. destruct (globals_run_at_clock input mem FEMPTY out events cap M price src)
as (ctx & st & r & final & C & D & E & O & obs).
destruct (crep_decls_at (SUC cap) (lowered_initial input mem FEMPTY)
(guest_crep_initial input mem) FrontendGlobals.globals (strlit "main") ctx st r final out)
as (res & u & run & out_ok & clocks & fs).
- unfold state_rel; repeat split; reflexivity.
- rewrite <-globals_eq; apply pan_globalsProof.ALL_DISTINCT_compile_top,structured_names.
- reflexivity.
- rewrite guest_crep_code,guest_uninlined; reflexivity.
- reflexivity.
- reflexivity.
- rewrite <-globals_eq; apply pan_globalsProof.compile_top_localised.
- rewrite <-globals_eq; apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact global_shape_limit.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u; split; [exact run|]. split; [exact out_ok|now rewrite <-fs].
Qed.
End Qz2e50.

Module Qz2e51.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1fa.

Import Qz1fb.
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz207 Qz2e4f Qz2e50.
Theorem loop_run_at_clock input mem target_mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
let k:=SUC cap in
exists ck r u, ck<=guest_entry_grade input mem k /\
evaluate (loopLang.Call None (Some first_name) [] None,guest_loop_initial input mem (k+ck) target_mem)=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct (crep_run_at_clock input mem out events cap source_mem priced src) as (r & u & E & O & obs).
assert (ok : r<>Some crepSem.Error) by (intros ->; exact O).
set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],s)=(r,u)) in E.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as simp.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in simp.
set (t:=guest_loop_initial input mem k target_mem).
assert (R : rels (priced_crep_state s) t guest_loop_context LN).
{ split; [repeat split; reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad; discriminate|].
split.
- change (code_rel2 guest_loop_context (crepSem.code (guest_crep_initial input mem))
(fromAList (compile_prog (ISA riscv_config) FrontendCrep.crep))).
rewrite guest_crep_code,loops_eq; exact entry_code_relation.
- split; [intros x y z m [bad _]; discriminate|]. split; [intros x y bad; discriminate|].
split; [intros x bad; contradiction|intros x y bad; discriminate]. }
destruct (crep_steps_sound _ _ r _ t _ _ simp ok R) as (ck & final & B & run & S & rest).
cbn [compile compile_exps] in run. match type of run with context [gen_temps ?x ?y] => change (gen_temps x y) with (@nil N) in run end.
cbn [MAP2 app nested_seq] in run; rewrite evaluate_Seq_Skip,entry_label in run.
exists ck,(nc_res r),final; split; [exact B|]. split; [exact run|].
split; [destruct r as [[]|]; exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End Qz2e51.

Module Qz2e52.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1fa.

Import Qz1fb.
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Import Qz20a Qz20b.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz20c Qz212 Qz217.



Import Qz218 Qz219.

Import stackSem.
Import Qz21a Qz21c Qz21b ExactAllocation.

Import Qz21e Qz1f1 Qz21f AllocationInit Qz221.



Import Qz222 Qz22c.


Import Qz1de.
Import Qz22d.

Import Qz2e20 Qz2e4f Qz2e50 Qz2e51.

(** 29 units of Loop fuel for each unit of the source clock. *)
Lemma loop_budget_at_clock input mem target_mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists fuel r u, fuel<=29*SUC cap /\
loopSem.evaluate (loopLang.Call None (Some first_name) [] None,guest_loop_initial input mem fuel target_mem)=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros M T price src.
destruct (crep_run_at_clock input mem out events cap M price src) as (q & v & E & O & _).
assert (ok:q<>Some crepSem.Error) by (intros ->; exact O).
assert (enough:q<>Some crepSem.TimeOut) by (intros ->; exact O).
pose proof (Qz2e22.guest_entry_grade_bound _ _ _ _ _ E ok enough) as grade.
destruct (loop_run_at_clock input mem target_mem out events cap M T price src)
as (extra & r & u & bound & run & outcome & trace).
exists (SUC cap+extra),r,u. split; [clear -bound grade; cbn zeta in *; lia|auto].
Qed.

Theorem word_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists k r u, k<=29*SUC cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k w)=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct (loop_budget_at_clock input mem _ out events cap M T price src) as (k & r & u & B & E & O & obs).
set (s:=guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) in *.
assert (ok : r<>Some loopSem.Error) by (intros ->; exact O).
assert (locals_ok : loop_to_wordProof.locals_rel (@LN N) (loopSem.locals (loopSem.set_clock k s)) (wordSem.locals (wordSem.set_clock k w))).
{ split; [split; [intros; exact Logic.I|intros x y [Hx _]; destruct Hx]|].
split; intros ? ? bad; discriminate. }
destruct (loop_to_wordProof.compile_correct (loopLang.Call None (Some first_name) [] None) (loopSem.set_clock k s)
r u (wordSem.set_clock k w) LN (Loc 1 0) (0,0)) as (v & wr & run & ff & post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute; intuition congruence|].
split; [discriminate|intros x Hx; destruct Hx]. }
exists k,wr,v; split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as [[vs|exc|bn|cn| |f|]|]; try contradiction; cbn [loop_outcome] in O.
- destruct post as (_ & -> & _); split; [reflexivity|exact O].
- subst wr; exact O.
Qed.

Theorem optimized_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists k r u, k<=29*SUC cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,
wordSem.set_clock k (wordSem.set_code (fromAList WordPipeline.optimized) w))=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct (word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)
as (k & r & u & budget & run & answer & events_ok).
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)
as (v & compiled & clk & trace & depth).
exists k,r,v; split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.
End Qz2e52.

Module Qz2e53.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qz1dc Qz1dd Qz1df Qz10 Qzc Qz1d Qz1de Qz22 Qz5 Qzf9 Qz22e Qze9.
Open Scope N_scope.

Import Qz22f Qz2e4f.

(** A bound on the source work gives half of it for the whole clock. *)
Theorem work_clock_budget input out budget :
input_work_budget input out budget -> input_clock_budget input out (budget/2).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(source_work_total statement_steps entry_call (set_clock k s0)) as [n W].
pose proof(bounded _ _ _ _ _ _ D I E O W) as Price.
assert(M:panSem.code (set_clock k s0)=guest_table) by exact(evaluate_decls_functions _ _ _ I).
pose proof(priced_work_clock entry_call (set_clock k s0) n entry_rate M W) as Paid.
rewrite E in Paid;change(2*k+surplus entry_call<=n+2*clock t) in Paid;lia.
Qed.
End Qz2e53.

Module Qz2e54.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz1f7 Qz1f5 Qz1f4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz227 Qz205 Qz206 Qz207 Qz20a.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qz228 Qz229 Qzf9 Qzf8 Qze9 Qz22 Qz1f Qz20c Qz22d.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import Qz1de.
Import GasLimit.
Import SourceSemantics Observations.
Import Qz2e20.

Import Qz2e23 Qz2e32 Qz2e33 Qz2e34 Qz2e35.



Import Qz2e36 Qz2e4d Qz2e4e Qz2e4f Qz2e52 Qz2e53.

(** A bound on the whole source clock of every covered input, and the
    certificate at 1888 native steps for each Stack clock tick. *)
Definition covered_clock C : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> input_clock_budget input out C.

Theorem clock_word_inputs C : covered_clock C -> word_inputs (29*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize (cost input gas out events src covered).
set (w:=unoptimized_word_start input ms).
assert (ret:lookup 0 (wordSem.locals w)=Some (Loc 1 0)).
{ change (lookup 0 (insert 0 (@Loc 64 1 0) LN)=Some(Loc 1 0));rewrite lookup_insert; destruct (decide (0=0));congruence. }
assert (gc:word_simpProof.gc_fun_const_ok (wordSem.gc_fun w)).
{ change (@word_simpProof.gc_fun_const_ok 64 (word_gcFunctions.word_gc_fun guest_data_conf));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert (restored:wordSem.set_code (fromAList WordPipeline.optimized) w=compiled_word_start input ms) by reflexivity.
rewrite <- restored. exact (optimized_run_at_clock input installed_pan_memory w out events C installed_pan_agreement
(installed_memory_relation input ms R) (installed_loop_relation input ms R) ret eq_refl eq_refl gc cost src).
Qed.

Definition clock_quote C := weighted_word_score (29*SUC C).


Theorem clock_certificate C : covered_clock C ->
Certificate (with_budget baselineSubmission (clock_quote C)) (finite (clock_quote C)).
Proof. intro cost. exact (optimized_word_certificate_weighted _ (clock_word_inputs C cost)). Qed.

(** The present bounds: one on run_attempt, or one on the source work. *)




Lemma work_covered_clock work : (forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> Qz1df.input_work_budget input out work) ->
covered_clock (work/2).
Proof. intros H input gas out events src covered. exact (work_clock_budget _ _ _ (H input gas out events src covered)). Qed.
End Qz2e54.

Module Qz2e55.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qze9 Qz2e18 Qz2e54.
Open Scope N_scope.

(** Any bound on the source work of the covered inputs gives a certificate:
    half of the work bounds the whole source clock. *)
Theorem clock_backend : backend_at_work (fun work=>clock_quote (work/2)).
Proof. intros work H;exact (clock_certificate (work/2) (work_covered_clock work H)). Qed.
End Qz2e55.

Module Qz2e56.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qze9 Qz2e18 Qz2e1a Qz2e54 Qz2e55.
Open Scope N_scope.
(** The plug-in point: any valid table of phase prices gives a certificate. *)
Theorem phase_certificate p : phases_ok p ->
Certificate (with_budget baselineSubmission (clock_quote (work_total p/2))) (finite (clock_quote (work_total p/2))).
Proof. intro H; exact (clock_backend _ (phases_cover_work p H)). Qed.
End Qz2e56.

Module Qz2e57.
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
Import SourceSemantics.

Import Base.
Import Qzed7 Qz464 Qz2c8 Qz1c37 Qzd95 Qz1bbd Qzdff Qz1cad Qze5 Qz248 Qz1c13 Qz1ca5 Qz45f Qz195d Qz1f26 Qz1f25 Qz1f28 Qz1f24 Qz191 Qz1c15 Qz17 Qz2ff Qz31f Qz7e Qz50 Qz51 Qz1233 Qz5 Qz100d Qz1c3a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition create_direct (writers:funname->bool) f:=stack_effect f ||bool_decide(f=strlit "u256_lt") ||
bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||writers f.
Definition create_checked writers:=checked_extra_effects gc_store(create_direct writers).
Definition create_reads f:=bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||
bool_decide(f=strlit "account_deployable").
Definition create_get f:=bool_decide(f=strlit "get_account").
Definition create_inc f:=bool_decide(f=strlit "increment_nonce").
Example create_segments:
create_checked create_get(before_mark gc_m1 gc_body)=true /\
create_checked (fun _=>false)gc_rej1=true /\
create_checked create_reads(before_mark gc_m2 gc_rest1)=true /\
create_checked create_inc gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition direct_gc {F}(o:state 64 F) ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=
forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation q s(qbb o ev rec)site f args.

Lemma gc_direct_keep {F}(s t o:state 64 F) ev rec stmt r writers:
create_checked writers stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
direct_gc o ev rec stmt s writers ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(qbb_data o x y ev rec E)).

assert(Calls:forall site f args,writes_or_reads(create_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold create_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply lexical_invocation_from_reached;exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;exact(charge_inv_q stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;exact(credit_inv_light stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q (fun x y=>qbb_data o x y ev rec) (fun p=>gc_store p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(qbb_data o x z ev rec(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold gc_store,cc_special in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply retclear_shape in Rc;subst q.
exact(retclear_light_r x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _;reflexivity. }
subst r0;destruct Ix as(Bx & Px).
split;[exact(light_refund_store_keep x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(buffered_refund_store x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(store_light_q x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.

(* One stage Seq(If c a Skip) b, returning. *)
Lemma direct_stage_light {F}(en u last o:state 64 F) ev rec c a b ret writers:
create_checked writers a=true ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached gc_body en(Seq(If c a panLang.Skip)b)u ->(forall s,reached gc_body en a s ->direct_gc o ev rec a s writers) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

Lemma direct_stage_x_light {F}(en u last o:state 64 F) ev rec c a b ex writers:
create_checked writers a=true ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached gc_body en(Seq(If c a panLang.Skip)b)u ->(forall s,reached gc_body en a s ->direct_gc o ev rec a s writers) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

(* The writer callbacks inside generic_create, restricted to the fragments its run actually reaches. *)

Definition direct_writers {F}(o:state 64 F) ev rec(en:state 64 F):=
direct_gc o ev rec(before_mark gc_m1 gc_body)en create_get /\
(forall s,reached gc_body en gc_col s ->direct_gc o ev rec gc_col s create_inc) /\
(forall s,reached gc_body en gc_rest1 s ->direct_gc o ev rec(before_mark gc_m2 gc_rest1)s create_reads).

Lemma no_direct {F}(o:state 64 F) ev rec q s:direct_gc o ev rec q s(fun _=>false).
Proof. intros site f args H;discriminate H. Qed.

Theorem direct_return_light {F}(en t o:state 64 F) ev rec ret:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->direct_writers o ev rec en ->
qbb o ev rec en ->evaluate(gc_body,en)=(Some(panSem.Return ret),t) ->
qbb o ev rec t \/
exists u last,reached gc_body en gc_rest2 u /\qbb o ev rec u /\
evaluate(gc_rest2,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Fe Gap(W1 & Wr & W2) Ien Run.
destruct create_segments as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(checked_prefix_path _ _ _ _ C1 _ _ _ _ _(reached_root gc_body en)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_direct_keep en pre o ev rec _ None create_get K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(qbb_data o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(direct_stage_light en u last o ev rec _ _ _ _ (fun _=>false) K2 Mu Fe Gap Site(fun s R=>no_direct _ _ _ _ _)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(qbb_frame o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(checked_prefix_path _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2 & last2 & Path2 & Site2 & _ & Bind2).
destruct(caller_path_exit_frame _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(before_mark_state _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(gc_direct_keep m pre2 o ev rec _ None create_reads K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(qbb_data o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:state_frame t=state_frame last2)by(rewrite Exit;exact Exit2).
destruct(direct_stage_light en u2 last2 o ev rec _ _ _ _ create_inc K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(qbb_frame o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

(* A throwing generic_create either keeps banks and buffer or throws from gc_rest2 entered with them. *)
Theorem direct_throw_light {F}(en t o:state 64 F) ev rec ex:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->direct_writers o ev rec en ->
qbb o ev rec en ->evaluate(gc_body,en)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb o ev rec t \/
exists u last,reached gc_body en gc_rest2 u /\qbb o ev rec u /\
evaluate(gc_rest2,u)=(Some(Exception(strlit "EvmErr")ex),last) /\state_frame t=state_frame last.
Proof.
intros M Fe Gap(W1 & Wr & W2) Ien Run.
destruct create_segments as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(throwing_prefix_path _ _ _ C1 gc_body en en t _ ex(reached_root gc_body en)Run)as[Pre|(u & last & Path & Site & Bind)].
{ left;exact(gc_direct_keep en t o ev rec _ _ create_get K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_direct_keep en pre o ev rec _ None create_get K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(qbb_data o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(direct_stage_x_light en u last o ev rec _ _ _ _ (fun _=>false) K2 Mu Fe Gap Site(fun s R=>no_direct _ _ _ _ _)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(qbb_frame o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(throwing_prefix_path _ _ _ C2 gc_body en m last _ ex SiteR Rest)as[Pre2|(u2 & last2 & Path2 & Site2 & Bind2)].
{ left;exact(qbb_frame o last t ev rec Exit(gc_direct_keep m last o ev rec _ _ create_reads K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(before_mark_state _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(gc_direct_keep m pre2 o ev rec _ None create_reads K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(qbb_data o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:state_frame t=state_frame last2)by(rewrite Exit;exact Exit2).
destruct(direct_stage_x_light en u2 last2 o ev rec _ _ _ _ create_inc K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(qbb_frame o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
End Qz2e57.

Module Qz2e58.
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
Import Qz1bea Qz1bf6 Qzdb Qz2da Qz1403 Qz1b19 Qz1bf Qz46 Qzd8a Qz1bd7 Qz13ff Qz1bed Qz17 Qz13a3 Qz90 Qzf08 Qz1911 Qz7e Qz5 Qz1d Qz1b14 Qzf2b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Import Qz13ce Qz13cb Qze5 Qz1c5 Qz10 Qzc Qz2df Qzed0 Qz50 Qz1c2 Qzed6 Qzed7 Qz45b.

Lemma target_slot {F}(a:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
let x:=(ev+n2w 112)%w in
kept_class ev rec x /\handler_outside ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Sx x.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
exact(conj Cls(conj Hd Cell)).
Qed.

Lemma target_checked_dispatch {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Check Fetch M Fr Gap St Call.
destruct(target_slot s ev rec Fr Gap St)as(Cls & Hand & Live).
set(a:=(ev+n2w 112)%w)in *;unfold gas_cell;fold a.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;unfold opcode_effect_check in Check.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(phrase_cell leaf en z ev rec fuel r a _ Check M Fr Gap Cls Live Run).
destruct r as[[| | | |rv|tag ex|evt]|];exact Good ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma target_load_dispatch input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->
(w2n op=53 \/exists c,w2n op=jump_byte c) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->executing_stack_state a ev rec ->evaluate(frame_dispatch_call,a)=(None,out) ->
bank_words a out ev rec /\gas_cell out ev 112=gas_cell a ev 112.
Proof.
intros D start Site Test Fetch M N Sx Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(target_slot a ev rec Fe Gap Sx)as(Cls & Hd & Cell).
set(x:=(ev+n2w 112)%w)in *.
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w).
{ intros i I Diff E;apply(f_equal w2n)in E;unfold x in E.
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:scratchStart<=w2n x).
{ destruct Fe as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Low;unfold x;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:bank_words a out ev rec /\memory out x=memory a x).
{ destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R & Fn).
exact(conj(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)
(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))
Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(jump_frame_banks c a out ev rec Fetch M Fe Gap Sx Call)
(jump_frame_cell c a out ev rec x Fetch M Fe Gap Cls (Ne 0 ltac:(lia) ltac:(lia)) Hd Cell Call)). }
exact Post.
Qed.
End Qz2e58.

Module Qz2e59.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1d99 Qz1d94 Qz1d86 Qz1cc1 Qz1d87 Qz1cc2 Qz1d95 Qz3 Qz2a5 Qz2e57 Qz13d6 Qz16f6 Qz1710 Qze5 Qz1cb1 Qz1f29 Qz1688 Qz45b Qz1017 Qz1f25 Qzf1e Qz17 Qzdfe Qz944 Qz390 Qz945 Qz7e Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Import Qz2ff Qz1f28 Qz46 Qzdb Qz464 Qzed7 Qz1f11 Qz466 Qz1233 Qz224b Qz1b14 Qz2e58 Qz51 Qz113c Qz45f Qz50 Qz31f Qz461.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").



Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition load_allowed f:=stack_effect f || arithmetic_reader 5 f || load_writers f.
Lemma load_allowed_ok:invariant_check neutral_statement load_allowed(function_body guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma high_target_banks {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
qbb origin ev rec s ->gas_cell s ev 112=gas_cell origin ev 112 ->
qbb origin ev rec t /\gas_cell t ev 112=gas_cell origin ev 112.
Proof.
intros Fr Gap G W Q Ptr;split;[exact(high_keys_banks origin s t ev rec Fr Gap G W (proj1 Q)(proj2 Q))|].
rewrite <-Ptr;unfold gas_cell;apply W.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition load_writer_run {F}(h x z:state 64 F):=
exists site f args body ls rt r,
load_writers f=true /\lreach(function_body guestFn_op_sload)h site x /\calls_here site f args /\
Qz7e.entry_call x f args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(r,z) /\finish_or_error r.

Theorem sload_observe {F}(I:state 64 F->Prop)(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->I x ->I y) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation (function_body guestFn_op_sload) h (fun x=>qbb h ev rec x /\I x) site f args) ->
(forall x z,load_writer_run h x z ->qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
set(Q:=fun y:state 64 F=>qbb h ev rec y /\I y).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq D By (B & Ptr);split;[exact(qbb_data h x y ev rec Eq B)|exact(Keep x y Eq D By Ptr)]).
assert(Lift:forall x z,load_writer_run h x z ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->
qbb h ev rec x ->I x ->Q z).
{ intros x z Call G H B W;exact(conj(high_keys_banks h x z ev rec Fr Gap G H (proj1 B)(proj2 B))(High x z Call B W G H)). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move load_allowed _ M load_allowed_ok r t (conj Live Init) Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold load_allowed in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply lexical_invocation_from_reached;exact(StackStep site f args Stack Here).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W). }
pose proof Ch as Writer.
unfold load_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Saved) En Body Flow.
assert(Call:load_writer_run h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(Lift x z Call _ _ W Saved);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Saved) En Body Flow.
assert(Call:load_writer_run h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
refine(Lift x z Call _ _ W Saved);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
refine(Lift x z Call _ _ W Saved).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros addr A;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr (N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
refine(Lift x z Call _ _ W Saved).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.

Theorem sload_frame {F}(I:state 64 F->Prop)(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,memory_globals y=memory_globals x ->I x ->I y) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation (function_body guestFn_op_sload) h (fun x=>qbb h ev rec x /\I x) site f args) ->
(forall x z,qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
exact(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames (fun x y Eq _ _=>Keep x y Eq) StackStep
(fun x z _=>High x z) Init Live Run Good).
Qed.

Theorem sload_light {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\gas_cell t ev 112=gas_cell h ev 112.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
refine(sload_frame (fun x=>gas_cell x ev 112=gas_cell h ev 112) h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ eq_refl Live Run Good).
- intros x y Eq Ptr;unfold gas_cell;rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr.
- intros site f args Stack Here x b ls rt o z At (W & Ptr) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(target_slot x ev rec Fr Gap (proj1(proj1 W)))as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x z W Ptr G H;exact(proj2(high_target_banks h x z ev rec Fr Gap G H W Ptr)).
Qed.
End Qz2e59.

Module Qz2e5a.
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
Import Qzd6b Qzdf9 Qz2485 Qz29a7 Qz1a59 Qz1f16 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qzf16 Qz17e Qz16f6 Qz1710 Qz16f8 Qze5 Qzf1d Qz17 Qzdfe Qzded Qz63 Qz17c6 Qz3c Qz50 Qz843 Qz18bb Qzd6c Qz5 Qz9fd Qz9ec Qz6b7 Qz170f Qz6b0 Qz8c.
Import Qz16ea.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* The storage key already belongs to the message layout.  Use that
   separation to admit a resident query without ordering the warm tables. *)
Lemma packet_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
packet_reservations c t bs tx msg fence first (fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(gas_cell e msg 160=Word(table_address b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
assert(Q:warm_query b hp(block_key_address bs)).
{ right;refine(allocated_region_supplies_resident_query hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size (-> & ->) Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_ & _ & _ & _ & TF & FM & _).
pose proof(proj2 Order)as BT.
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Pre:preserves_reservations c e bs tx msg fence first).
{ refine(buffer_reservations c e (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88) _ Order G1 D1 B1 (fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(packet_reservations_trans c e _ bs tx msg fence first (fun _ _=>True) (packet_reservations_low c e _ _ _ _ _ _ Pre _) _).
{ intros ptr LoP _;apply U1;right;lia. }
refine(packet_reservations_trans e u2 _ bs tx msg fence first (fun _ _=>True) _ (packet_reservations_frame u2 _ bs tx msg fence first (fun _ _=>True) Final)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(warm_query_owned e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field) Tb2 Hp Q T K V Run2)as(Post & Keep & _).
split;[exact(runtime_table_restriction u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc (or_intror Hit) Cell).
Qed.
End Qz2e5a.

Module Qz2e5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2485 Qz29a7 Qz1d93 Qz1d94 Qz1d95 Qz3 Qzf16 Qz16f6 Qz1710 Qze5 Qz1688 Qz45b Qz1017 Qz1f25 Qz2e59 Qzf1e Qz17 Qzdfe Qza4 Qz944 Qz2ff Qz945 Qz31f Qz7e Qz2e5a Qzd6c Qz5 Qz100d Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem packet_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>packet_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first)
by exact(proj1(P _ (proj1 Links))).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->Pass x z).
{ intros G W;refine(packet_reservations_low x z _ _ _ _ _ _ (buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _) _).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
refine(packet_reservations_trans x c z bs tx msg fence first _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
pose proof(packet_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia) Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order (rt_same x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl) Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post & Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+ exact(Get eq_refl v eq_refl).
Qed.
End Qz2e5b.

Module Qz2e5c.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10cd Qz12de Qzc7e Qz3 Qz10c6 Qz16f1 Qz12dd Qz1686 Qz31f Qz50 Qz5 Qz100d.
Import Qz1f12 Qz321 Qz13e9 Qz7e Qz17 Qz51 Qze5 Qzef9 Qz45b Qz45f Qz4b Qz13e8.
Import Parameters.
Import Qz1a3 Qzed7.
Import Qz2ff.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Lemma load_exit_words {F}(h t x z:state 64 F) ev rec site args body ls rt r v:
mapped h ->frame_record ev ->startup_stack z ev rec ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(mapped_preserved _ _ _ _ Body Mx)as Mz.
destruct(first_mark_run storage_binding (strlit "get_storage") (function_body guestFn_op_sload)
storage_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold storage_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(p & l & ty & w & u & _ & _ & _ & _ & Later)].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(storage_phrase,mid))as[out last]eqn:Exit.
destruct(caller_path_exit_memory _ _ _ _ _ Prefix out last Exit)as(end_ & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
cbn[calls_here]in Here;destruct Here as(_ & Ha);subst args.
destruct En as(vs & Args & Look & Left).
unfold storage_phrase in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_ && _)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in *;set(entry:=s)in * end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as <- <-.
destruct(stack_phrase_catalog_footprint tail entry y ev rec 5 result
ltac:(vm_compute;reflexivity) Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_ & _ & Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as <- <-;destruct Good.
Qed.
End Qz2e5c.

Module Qz2e5d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz29a7 Qz1d99 Qz3 Qze5 Qz45b Qz1f25 Qz1f28 Qz2e59 Qzf1e Qz17 Qzdfe Qz1aab Qz31f Qz7e Qz2e5b Qz1a51 Qz5 Qz100d Qz13e9 Qz9ec Qz6b7 Qz162.
Import Qz2e5c Qz1f29 Qz944 Qz945 Qz1b0a Qz67b Qz51 Qzf0b Qz2ff.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition load_words {F}(x z:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):=
forall X,runtime_tables_owning x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->contained_word b len addr ->
memory z addr=memory x addr.

Theorem packet_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>packet_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->load_words x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->
load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
(* Once get_storage returns, the suffix is stack-only. The second
    disjunct therefore records the final result without re-establishing
    a table invariant at the end of the storage lookup. *)
set(Done:=load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (or_introl(packet_reservations_frame h h _ _ _ _ _ _ eq_refl)) Q Run Good)).
- intros x z E D B [Prior|Result];[left|now right].
refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior (packet_reservations_low x z _ _ _ _ _ _ _ _)).
+ intros owns R;refine(runtime_tables_heap_frame x z _ _ _ _ _ owns R D B _ _).
* intros k _;now rewrite(f_equal snd E:globals z=globals x).
* intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+ intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At (Bank & Prior) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior (packet_reservations_low x z _ _ _ _ _ _ _ (fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp & _ & _ & _ & Hp & A & Lim & _).
refine(owning_heap_frame x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank [Prior|Result] Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
pose proof(load_exit_words h t x z ev rec site args body ls rt o v M Fr (proj1(proj1(proj1 Bz))) Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx & Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold contained_word in Cell;lia. }
left;refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior
(packet_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qz2e5d.

Module Qz2e5e.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qz2a0 Qz1701 Qz3 Qz2f5 Qz437 Qz160b Qz1bf Qz46b Qz22 Qz99a Qz9cc Qz9e6 Qz1702 Qz99b Qz6ae Qz400 Qz191 Qz17 Qz2ff Qz321 Qz9e5 Qz19d Qz7e Qz9b3 Qz5f2 Qz46c Qz1a3 Qz160c Qz5 Qz1d Qz9b4 Qz1a2 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition block_key_bounds {F}(s:state 64 F):=exists bs key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)evm_key_name=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem state_init_key_bounds {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
block_key_bounds t.
Proof.
intros M Base Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(A:reached Qz1d.entry_call start (allocate_global_bytes(strlit "bs")80) u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(block_allocation_evm_key start u (allocate_global_bytes(strlit "bs")80) M Base eq_refl A)as(ws & BaseW & AlW & _ & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact BaseW|];split;[exact AlW|];split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) eq_refl _ _ Init);cbn [snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.

Theorem initialized_block_key_bounds input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->block_key_bounds st.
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
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_key_bounds start _ _ _ M (declaration_base _ _ _ D) E Run).
Qed.

Theorem initialized_dispatch_key_bounds input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->block_key_bounds s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_bounds input ctxt s0 k st D Reach)as(bs & ws & BaseW & Al & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact BaseW|];split;[exact Al|];split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qz2e5e.

Module Qz2e5f.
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
Import Qz11a8 Qz1 Qz1bf Qz113c Qz17 Qz90 Qz1919 Qz1197 Qz2e57 Qz1f25 Qz1cd2 Qz206e Qze5 Qz13ce Qz1403 Qz7e Qz50 Qz51 Qz3 Qz5 Qz1d Qz1f28.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Theorem simple_dispatch_handler {F}(s t:state 64 F) ev rec op:
List.In op simple_ops ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
(forall h,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->mapped h ->qbb s ev rec h ->
forall u r,evaluate(function_body(simple_decl op),h)=(r,u) ->Qz45b.finish_or_error r ->qbb s ev rec u) ->
evaluate(frame_dispatch_call,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Byte Fetch M Fe Gap Sx Bf WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w op)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(frame_call_split s t ev rec(n2w op)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_ & Bad & _)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(o,t') ->
state_frame z=state_frame t' ->Qz45b.finish_or_error o ->bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
pose proof(qbb_frame s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(qbb_frame s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B & P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w op)) z op _ _ rv(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w op)) z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
End Qz2e5f.

Module Qz2e60.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import Qz3 Qz2f5 Qz2f4 Qz1bf Qz46b Qz99a Qz1702 Qzea5 Qz99b Qz12ff Qz891 Qz9e3 Qz60f Qzc61 Qz19d Qz7e Qz12f9 Qzc77 Qz1a3 Qz890 Qz5 Qz1d Qz9ae Qz18d0 Qz162 Qz4b Qzea7 Qzc31 Qzaea.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
Theorem dispatch_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")outside_state_init root_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_root_cache input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys root_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at en base ->w2n hp<=w2n base<=w2n heap_limit ->
witness_cache_after_workspaces start ws ->witness_storage_cache en hp ws item ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,heap_ptr_at last stop /\ w2n base<=w2n stop<=w2n heap_limit /\ witness_storage_cache last stop ws item /\
(forall lo hi,protected_witness_forest en ws hp lo hi ->protected_witness_forest last ws hp lo hi) /\
witness_older_frame start en last hp.
Proof.
intros D start Sys Visit Prior Saved H (Fit & Max) Workspace Cache Run Time.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(dispatch_nibble_origin input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(returning_marked_heap_floor root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (root_read,en) Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:witness_older_frame start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr (Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(witness_word_kept_sr en last addr ret Ce);[|exact Run].
exact(initialized_witness_word_sr input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia) Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(witness_cache_word_frame en last hp stop ws item Cache ltac:(lia) Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(protected_witness_forest_frame en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qz2e60.

Module Qz2e61.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import Qz1eec Qz1eea Qz3 Qz154 Qz2e60 Qz2f4 Qz436 Qz1bf Qz22 Qz431 Qz17 Qz2ff Qz60f Qz13d7 Qz19d Qz63b Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1eeb Qz13d8 Qz165e Qz1d85 Qz162 Qz4b Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

Local Lemma storage_get_binding:after_storage_mark=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

(* Entries: from the read-mark state, the witness storage cache instance reaches every
   ws_storage_trie entry unchanged, with the heap pointer there. *)
Theorem dispatch_cache_entries input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark before ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->
heap_ptr_at before h ->w2n h<=w2n heap_limit ->witness_storage_cache before h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->
reached after_storage_mark before cache_body cache ->
exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:Qz7e.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _) end.
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=guest_table)by exact Cb.
unfold cache_reader_body in Tail,R1;cbn[function_body guestFn_ws_get_storage body]in Tail,R1.
(* the ws_storage_root_of binding *)
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T1);
first[exact C1|match goal with Enter:Qz7e.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A) end]].
match goal with
| Enter:Qz7e.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(function_body guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(function_body guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(dispatch_root_cache input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(witness_cache_frame_eq before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=guest_table)by exact(proj1(mapped_preserved _ _ _ _ RootRun Me0)).
(* the memeq binding *)
destruct(reach_first _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:Qz7e.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A) end]].
match goal with
| Enter:Qz7e.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP guest_table(strlit "memeq")=Some(ps,(function_body guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:state_frame z2=state_frame e1)by exact(comparison_preserves_frame e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=guest_table).
{ change(code(state_frame u2)=guest_table);change(code(state_frame z2)=guest_table);rewrite EqFr;exact Cu1. }
(* the empty-root test *)
destruct(reach_first _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(skipped_return_state _ _ _ _ Skip)as Same;subst w end.
(* the ws_storage_trie binding *)
destruct(reach_first _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:Qz7e.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A) end]].
match goal with Enter:Qz7e.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,state_frame x=state_frame u2 ->state_frame x=state_frame z0).
{ intros x Ex;rewrite Ex;change(state_frame z2=state_frame z0);rewrite EqFr;reflexivity. }
destruct(reach_first _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,heap_ptr_at ?c _ /\_=>
assert(F0:state_frame c=state_frame z0)by(apply Fr;reflexivity);
exists stop;split;[change(heap_ptr_at(state_frame c)stop);rewrite F0;exact Hz|exact(witness_cache_frame_eq z0 c stop ws item F0 Wz)] end.
- exfalso;unfold cache_body in E5;cbn[function_body guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(no_cache_reach _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

Theorem dispatch_cache_from_mark input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz1d.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
sload_before_world start h -> cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(sload_cache_origin h en (path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Sys At)) Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(dispatch_cache_entries input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End Qz2e61.

Module Qz2e62.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qzcec Qz2f5 Qz1bf Qz46b Qz99a Qz1702 Qzd18 Qz99b Qz9e3 Qz9e5 Qz19d Qz7e Qz1a3 Qz890 Qz5 Qz1d Qzaea.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Theorem dispatch_nibble_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.

Lemma dispatch_block_same {F}(s t:state 64 F) p:code s=guest_table ->
reached frame_dispatch_call s p t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C Path.
exact(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call s p t C
ltac:(vm_compute;reflexivity) Path)).
Qed.
End Qz2e62.

Module Qz2e63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz975 Qz441 Qz464 Qz1d92 Qz1cc0 Qz1ee9 Qz1d88 Qz1da1 Qz3 Qz2f5 Qz2e62 Qz2f4 Qz1a9d Qz16f1 Qz436 Qz1bf Qz5db Qz5d9 Qz97e Qz1688 Qz6c0 Qz17 Qz2ff Qz60f Qz62f Qz43c Qz1242 Qz19d Qz63b Qz7e Qz9ff Qz51 Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz5f Qz4b Qz1e16 Qz1ee8 Qzd10.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=is_call_to(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(excluded_entry leaf_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qz2f5.entry_ok nibble_buffer gs_allow)(functions guestAst)=true /\
Qz2f5.keeps_key nibble_buffer gs_allow witness_optional=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem dispatch_account_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys witness_optional s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(witness_optional,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Arena:guest_arenas s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(paired_source_arena leaf_site start s witness_optional lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(dispatch_nibble_order input ctxt s0 k sys witness_optional s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached witness_optional s p u ->FLOOKUP(globals u)nibble_buffer=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_same)_ _ _ _ C (proj2 nibble_same)A));exact N. }
assert(Fl:pointer_property(above_floor 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n sponge_frontier<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n heap_limit<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n heap_limit).
{ rewrite(dispatch_block_same sys s _ (path_code _ _ (proj1 M) _ _ Sys) Path),Base in G;injection G as <-;exact BsBound. }
refine(witness_high_cell_frame s t a nib _ 0 C ltac:(lia) ltac:(lia) Top Nib Fl
(witness_layout_direct start s M B Root) _ Run Logic.I).
refine(witness_decoder_high start s a sp M B (installed_root_constants input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(reached_exit_clock _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(paired_source_arena decode_site start u decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem dispatch_storage_root_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_ws_storage_root_of)s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[function_body guestFn_ws_storage_root_of body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(witness_optional,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys witness_optional(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity)
y last _ (lreach_code _ _ _ _ C L) Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(dispatch_account_high input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Theorem dispatch_reads_from_trie input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys world_body x ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals x) ->lower<=clock t ->
evaluate(world_body,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
storage_trie_frames x sp lower floor ->world_state_reads x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(storage_cursor_at x y world_body sp site Mx Ptr (proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(reached_return_time _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K (N.le_trans _ _ _ Time T) Body)].
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ (proj1 Mx)At) En Fn)as ->.
intros a A;exact(dispatch_storage_root_high input ctxt s0 k sys _ z sp lower val base D M B Sys
(reached_trans _ _ _ _ _ _ Path Call) U P Base Limit K (N.le_trans _ _ _ Time T) Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End Qz2e63.

Module Qz2e64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1d99 Qz1cc2 Qz1d88 Qz1d9f Qz3 Qz2e62 Qz13d6 Qz1d9e Qz1bf Qz1688 Qz17 Qz1242 Qz19d Qz7e Qz1a3 Qz5 Qz100d Qz1d Qz8b Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Lemma dispatch_trie_frame input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys world_body s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
forall site x,lreach world_body s site x ->
Qz7e.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
unchanged_above x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _ L))as Site.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(dispatch_nibble_order input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
rewrite(dispatch_block_same sys x _ (path_code _ _ (proj1 M) _ _ Sys) Site),G in B;injection B as <-.
assert(Fn:FLOOKUP guest_table(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(function_body guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(trie_lookup_frame (set_locals ls(dec_clock x))t v nib C N ltac:(lia) Run)as(_ & Keep).
intros a A;change scratchStart with (w2n heap_limit)in A;exact(Keep a ltac:(lia)).
Qed.

Theorem dispatch_read_frames input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
world_sites h rec ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run (Ms & _) Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Ms) En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(world_read_at (set_locals ls(dec_clock s))top (w2n rec) Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call (or_introl Root) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_introl Trie)) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_intror Hash)) Entry Body).
- intros a A;exact(dispatch_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _ (executing_stack_floor s ev rec(proj1 Bank))A)).
Qed.
End Qz2e64.

Module Qz2e65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1d95 Qz1d97 Qz3 Qz2e57 Qz13d6 Qz13ce Qz1704 Qz16f5 Qz16ff Qz1bf Qze5 Qz113c Qz1f29 Qzd57 Qz45b Qz1017 Qz1f25 Qz17 Qzdfe Qzf17 Qzd6c Qz5 Qz2e5f Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Definition transient_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "set_transient_storage").
Lemma transient_checked:create_checked transient_writers(function_body guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem transient_light {F}(h t o:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
qbb o ev rec h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
qbb o ev rec t.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(gc_direct_keep h t o ev rec _ r transient_writers transient_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold transient_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At (Bank & Buf) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1 Bank))as Floor.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt rv kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(high_keys_banks o x z ev rec Fr Gap _ _ Bank Buf);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At (Bank & Buf) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1 Bank))as Floor.
refine(high_keys_banks o x z ev rec Fr Gap _ _ Bank Buf).
+ exact(transient_frame_keys x z args b ls rt rv (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt rv
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Floor Addr)).
Qed.

Theorem transient_dispatch {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
qbb s ev rec t.
Proof.
intros Ms Fr Gap St Buf R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
refine(simple_dispatch_handler s t ev rec 93 ltac:(cbn;tauto) Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh Live z r Body Flow.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
refine(transient_light h z s bs pl rows n bo arr tx log builder msg fence first ev rec kb r
Mh Ready (proj1(proj1(proj1(proj1 Live)))) Fr Gap _ Fit Before After _ _ _ Order Live Body Flow);
now rewrite G.
Qed.
End Qz2e65.

Module Qz2e66.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz2e5e Qz13ce Qz1bf Qze5 Qz113c Qz22 Qz1ba9 Qz1baa Qzd57 Qz1f25 Qz2e65 Qz17 Qz2ff Qz7e Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition transient_journal (s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Theorem transient_initialized input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->transient_journal s ev rec ->qbb s ev rec t.
Proof.
intros D start Site Fetch Run St Buf Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
exact(transient_dispatch s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site) Fr Gap St Buf R Key ltac:(change sourceBase with 2701131776 in Lo;lia)
Space Before After J Cap Sk Order Fetch Run).
Qed.
End Qz2e66.

Module Qz2e67.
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
Import Qz2da Qz13d6 Qz13ce Qz436 Qz46 Qze5 Qz1192 Qz1bed Qz90 Qzd6c Qz5 Qz1b14.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition receipt_root {F}(s:state 64 F) msg:=
exists bs pl rows n bo arr tx log builder fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs.

Lemma receipt_root_indexes {F}(s:state 64 F)msg bs pl rows n bo arr tx log builder other fence first:
receipt_root s msg ->lookup_indexes s bs pl rows n bo arr tx log builder other fence first ->
w2n sponge_frontier<=w2n bs /\
exists p rs count b ar lg tag f j,lookup_indexes s bs p rs count b ar tx lg tag msg f j.
Proof.
intros(b0 & p & rs & count & b & ar & t0 & lg & tag & f & j & R & Low)(T & Index).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & V & _).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & H & _).
rewrite G in B;injection B as <-;rewrite H in V;injection V as <-.
split;[exact Low|exists p,rs,count,b,ar,lg,tag,f,j;exact(conj R Index)].
Qed.

Lemma receipt_root_low {F}(s:state 64 F)msg:
receipt_root s msg ->w2n(msg+n2w 32)%w+8<=scratchStart.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & first &
(hp & _ & _ & _ & _ & _ & Limit & _ & _ & _ & Fit & Top & _) & _).
change(w2n hp<=scratchStart)in Limit.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma below_cell {F}(a:state 64 F)ev rec x v:
w2n x+8<=scratchStart ->executing_stack_state a ev rec ->memory a x=v ->cellP a ev rec x v.
Proof.
intros Low St Eq;split;[exact St|split;[|exact Eq]].
destruct St as((_ & _ & _ & base & sp & cap & fp & top & B & _ & _ & _ & _ & Floor & _) & _).
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;left;lia.
Qed.

Lemma below_slot {F}(a:state 64 F)ev rec x:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->w2n x+8<=scratchStart ->
kept_class ev rec x /\handler_outside ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Live Low.
pose proof(executing_stack_floor a ev rec Live)as Floor.
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(A:forall i,i<=232 ->x<>(ev+n2w i)%w).
{ intros i Size E;rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Low|intros i I;apply A;cbn in I;lia]|].
split;[split;[intros i I;apply A;cbn in I;lia|]|exact(below_cell a ev rec x _ Low Live eq_refl)].
intro E;rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2e67.

Module Qz2e68.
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
Import Qzd6b Qz22ee Qzdb Qz3 Qz1 Qz46 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qzdeb Qzddf Qzefd Qz17a3 Qz16f0 Qzd6c Qz1172 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma transaction_update_root {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros R Member Field M T Body.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Field)as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab.
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & FM & Top & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo & Size & End).
assert(Cell:contained_word fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma tx_jset_root {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros Value Visit Run.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ apply(runtime_tables_across_journal s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(gas_cell(state_frame t)msg 32=gas_cell s msg 32);rewrite End.
refine(eq_trans (transaction_update_root en last bs pl rows n bo arr tx log builder msg fence first spec tab v
In Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) _).
exact(proj1(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp stop
Layout In Ptr After Domain Byte Frame)).
Qed.

Lemma tx_jdel_root {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & _ & _ & _ & _ & _ & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z (msg+n2w 32)%w)Early).
- change(gas_cell(state_frame t)msg 32=gas_cell s msg 32);rewrite End.
exact(eq_trans (transaction_update_root en last bs pl rows n bo arr tx log builder msg fence first spec tab v
Live Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval))
(proj1(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp top
Layout Live Ptr After Dom Byte Frame))).
Qed.
End Qz2e68.

Module Qz2e69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz16ea Qz2f9 Qz464 Qz2a0 Qz1d96 Qz1cc0 Qz101c Qzdb Qz3 Qz16db Qz17e Qz16f6 Qz16f2 Qz16f4 Qz1710 Qz16f5 Qz46 Qze5 Qz16e9 Qz1688 Qzd57 Qz45b Qz17 Qzdfe Qz944 Qz63 Qz945 Qz1647 Qz1242 Qz31f Qz7e Qz2e68 Qzd6c Qz5 Qz13ac Qz100d Qz9ec Qz6b7 Qz6b0 Qz162 Qz8c Qz12b9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qz1242.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qz1242.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qz1242.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem owner_jcall_root {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
Qz7e.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell u msg 32.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f2.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(tx_jset_root _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz16f2.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(tx_jdel_root _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run).
Qed.
Theorem transient_journal_root {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Qz7e.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell u msg 32.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(owner_jcall_root u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret
Owner Before After Kind Enter Run).
Qed.
Definition journal_tail_root {F}(e:state 64 F)(msg:word 64):=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell u msg 32.

Lemma transient_root_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_root e msg.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz7e.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(transient_journal_root e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I).
Qed.
Theorem transient_root {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell e msg 32.
Proof.
intros M R Before After J Cap Sk Order So Run.
set(a:=(msg+n2w 32)%w).
change(memory t a=memory e a).
pose proof(transient_root_tail e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
assert(Off:w2n a=w2n msg+32)by(unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Past:w2n(block_key_address bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz1688.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & _).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
pose proof(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest)as Keep.
unfold gas_cell in Keep;fold a in Keep;rewrite Keep.
destruct(store_eval_frame _ _ _ _ E5)as(_ & _ & _ & Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_root {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz7e.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell y msg 32.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_root _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run).
Qed.
End Qz2e69.

Module Qz2e6a.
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
Import Qz472 Qzed7 Qz464 Qz224b Qz1d80 Qz1f11 Qz1d95 Qz1d98 Qz1d97 Qzdb Qz3 Qz1 Qz2e5e Qz2df Qz2da Qz13d6 Qz13ce Qz1704 Qz16f5 Qz16ff Qz1bf Qz46 Qze5 Qz1cb1 Qz22 Qz1ba9 Qz1baa Qzd57 Qz45b Qz1bed Qz1017 Qz2e66 Qz17 Qzdfe Qz1bdc Qz90 Qz2ff Qz10 Qz7e Qzf17 Qz50 Qz51 Qz2e58 Qz1233 Qz1919 Qz5 Qz1cd2 Qz100d Qz1d Qzc Qz1b14 Qz9ec Qz6b7 Qzed0 Qz4b.
Import Qz2e67 Qz2e69 Qzd6c.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

(* The caller supplies the handler effect. Both dispatcher exits, including
   the EvmErr handler, then preserve the observed word. *)
Lemma routed_target_cell {F} main(start a out:state 64 F)ev rec op addr name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
(forall h y r,reached main start body h ->
state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Route Lookup Site Fetch M Fe Gap Low Hand Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,state_frame y=state_frame x ->cellP x ev rec addr(memory a addr) ->cellP y ev rec addr(memory a addr)).
{ intros x y SF St;exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(_ & Keep).
rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same.
Qed.

Lemma simple_target_cell {F} main(start a out:state 64 F)ev rec op addr:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intro Byte;exact(routed_target_cell main start a out ev rec op addr _ _ (simple_route op Byte)(simple_fn op Byte)).
Qed.

Theorem transient_target_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
(w2n rec<=w2n addr \/addr=(msg+n2w 32)%w) ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(LowWord:w2n(msg+n2w 32)%w+8<=scratchStart)by
(pose proof R as(p & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Size & End & _);change(w2n p<=scratchStart)in Lim;lia).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(high_cell_step x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
assert(Away:w2n kb+32<=w2n(msg+n2w 32)%w)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words (msg+n2w 32)%w (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(high_cell_step x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_root h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow)(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_observe input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(addr=(ev+n2w 112)%w \/addr=(msg+n2w 32)%w) ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Cells:kept_class ev rec addr /\handler_outside ev rec addr /\cellP s ev rec addr(memory s addr)).
{ destruct Mode as[->| ->];[exact(target_slot s ev rec Fr Gap St)|].
apply below_slot;[exact Fr|exact Gap|exact St|].
change(w2n heap_limit)with scratchStart in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Cells as(Clear & Hand & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_target_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- destruct Mode as[->|Same];[left|now right].
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem transient_target input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->transient_journal s ev rec ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start Site Fetch Run St Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
exact(transient_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first _
D Site Fetch Run St Fr Gap R Before After J Cap (or_introl eq_refl)).
Qed.
End Qz2e6a.

Module Qz2e6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1d99 Qz3 Qz2f5 Qz2e5e Qz13ce Qz1bf Qze5 Qz113c Qz22 Qz99a Qz1ba9 Qz1baa Qz1f25 Qz2e59 Qzf1e Qz17 Qz2ff Qz9e5 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz2e5f Qz1d Qz9ec Qz6b7.
Import Qz1f28 Qz2e6a Qz2e58 Qz1cd2 Qz13d6 Qzdb Qz45b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,
reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->
forall bs pl rows n bo arr tx log builder msg fence first a b,
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.

Theorem storage_load_target input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
storage_read_frames s ev rec ->qbb s ev rec t /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sload)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sload,h)=(r,z) ->finish_or_error r ->
qbb s ev rec z /\gas_cell z ev 112=gas_cell s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key. }
pose proof(sload_light h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live)))) Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia) Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live)) Body Flow)as(((Stack & Obs) & Bz) & Slot).
split;[|unfold gas_cell;rewrite <-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(simple_dispatch_handler s t ev rec 84 ltac:(cbn;tauto) Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(target_slot s ev rec Fr Gap St)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack & Obs) & Bz) & Slot).
destruct(target_slot z ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold gas_cell in Slot;now rewrite <-Slot.
Qed.
End Qz2e6b.

Module Qz2e6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1eea Qz1da0 Qz1da1 Qz3 Qz2e62 Qz2e63 Qz2e64 Qz437 Qz13d6 Qz13ce Qz1bf Qz22 Qz2e6b Qz17 Qz60f Qz19d Qz7e Qz9ff Qz1a3 Qz5 Qz1d.
Import Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition dispatch_cache lower (s:S)(ev rec:word 64):=forall h,
reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->cache_at_sload h lower.

Theorem dispatch_cache_frames input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,t) ->
lower<=clock t ->executing_stack_state s ev rec ->dispatch_cache lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs0 & Ts & _).
rewrite(dispatch_block_same s h _ (path_code _ _ (proj1 M) _ _ Sys) Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P (Cache h Body E))as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ EndTime (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec Live)(dispatch_reads_from_trie input ctxt s0 k s x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec Live) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(dispatch_read_frames input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
exact Frames.
Qed.
End Qz2e6c.

Module Qz2e6d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1d99 Qz3 Qz2f5 Qz2e5e Qz13ce Qz1bf Qze5 Qz113c Qz22 Qz99a Qz1ba9 Qz1baa Qz1f25 Qz2e59 Qzf1e Qz17 Qz2ff Qz9e5 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz2e5f Qz1d Qz9ec Qz6b7.
Import Qz2e61 Qz2e6c Qz2e62 Qz1eed Qz20cd Qz60f Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition load_cache_head(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b /\
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first.

Theorem dispatch_cache_of_head input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,t) ->
lower<=clock t ->executing_stack_state s ev rec ->frame_record ev ->
load_cache_head start s ev rec ->dispatch_cache lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & L & Head) h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same s h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(TimeS:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(dispatch_cache_from_mark input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(sload_world_from_get start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _
ltac:(change sourceBase with 2701131776 in Lo;lia) Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End Qz2e6d.

Module Qz2e6e.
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
Import Qzd6b Qzf0a Qzdb Qz3 Qz16f3 Qz1 Qz17e Qz16f6 Qz1710 Qz16f8 Qz46 Qze5 Qz17 Qzdfe Qzded Qz63 Qz3c Qz50 Qz843 Qzefd Qzd6c Qz1571 Qz5 Qz67b Qz9fd Qz9ec Qz6b7 Qz170f Qz6b0 Qz162 Qz8c.
Import Qz16ea.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* A warm insert protects both the recipient and the witness forest below
   the block record. Only the segment used in the frame rule changes. *)
Definition storage_protected_word (bs msg ptr:word 64):=
ptr=(msg+n2w 32)%w \/ (88<=w2n ptr /\w2n ptr+8<=w2n bs).

Lemma selected_set_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o spec tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall ptr,storage_protected_word bs msg ptr ->memory t ptr=memory s ptr.
Proof.
intros R Member Field M T K V Run ptr Protect.
destruct(runtime_selected_segments s bs pl rows n bo arr tx log builder msg fence first
o spec tab R Member Field)as(hp & row & Hp & Hi & Address & Ready & Apart & Bounds).
subst tab.
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & FM & Top & Fit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct Protect as[->|[Low High]].
2:{ assert(Older:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Older)as(Lb & Sz & HiB).
refine(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run (n2w 88) _ ptr Lb Sz HiB
(proj1(apart_as_segments _ _)Apart _ _ Older) _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo & Size & End).
assert(Cell:contained_word fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
Qed.

Lemma storage_warm_word {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
forall ptr,storage_protected_word bs msg ptr ->memory t ptr=memory c ptr.
Proof.
intros M Fr Ev Sk Links Order Rx Run ptr Protect.
pose proof(proj1 M)as C.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Rx as(h & _ & _ & _ & _ & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof Fr as(EvLo & EvHi & _);change scratchEnd with 2965299200 in EvHi.
change(w2n h<=scratchStart)in Hy.
destruct Order as(KL & KH).
assert(Lw:w2n(block_key_address bs)+52<=w2n(ev+n2w 176)%w)
by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Lm:forall i,i<=176 ->w2n(block_key_address bs)+52<=w2n(msg+n2w i)%w)
by(intros i I;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia).
assert(Link:load_table(memory x1)ev 176=load_table(memory x1)msg 160).
{ change(memory x1)with(memory z1);unfold load_table;rewrite !U1 by(right;first[exact Lw|apply Lm;lia]);exact(proj2 Links). }
assert(Field:gas_cell e msg 160=Word tab)by exact(theword_cell x1 _ _ tab Slot Link).
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
pose proof(selected_set_word e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)tab _ _ v2 Re warm160 Field Me T K V Run2 ptr Protect)as Keep.
unfold gas_cell in *;rewrite(f_equal memory Final:memory(leave_local c u1(strlit "k"))=memory u2),Keep.
destruct Protect as[->|[Lo Hi]].
- exact(U1 _ (or_intror(Lm 32 ltac:(lia)))).
- apply U1;left;lia.
Qed.




Lemma storage_warm_root {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
gas_cell t msg 32=gas_cell c msg 32.
Proof.
intros M Fr Ev Sk Links Order Rx Run.
exact(storage_warm_word c t bs pl rows n bo arr tx log builder msg fence first ev v M Fr Ev Sk Links Order Rx Run _ (or_introl eq_refl)).
Qed.
End Qz2e6e.

Module Qz2e6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1ef2 Qz1cc4 Qz21e4 Qz2132 Qz229e Qz2135 Qz2136 Qz229c Qz229d Qz3 Qz2a5 Qzf16 Qz16f6 Qz1710 Qze5 Qz1688 Qz12dd Qzf1e Qz17 Qzdfe Qz19a2 Qza4 Qz1aa8 Qz1aaa Qz2ff Qz31f Qz7e Qz50 Qz51 Qz2e6e Qzd6c Qz5 Qz100d Qz9ec Qz6b7 Qz1175 Qz4b.
Import Qz248f Qz2492.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem receipt_before_reads {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall u site args,lreach opcode h site u ->calls_here site(strlit "warm_storage_key")args ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d) /\
(forall x site args,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=original_phrase /\call_records h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
set(P:=fun u:state 64 F=>(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\call_records h u tx msg /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,readable_block h bs addr ->readable_block u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (Sl & E & R & Cu & K).
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(call_records_trans h u z tx msg R(call_records_frame u z tx msg Eq))|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(readable_block_frame u z bs addr Eq(K addr A)). }
assert(Initial:P h)by (split;[intros;reflexivity|exact(conj Ev(conj(call_records_frame h h tx msg eq_refl)(conj Ch(fun addr A=>A))))]).
set(Q:=fun u:state 64 F=>P u /\exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(PrefixSlab:forall (u z:state 64 F),
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~sstore_stack_cells ev ptr ->memory z ptr=memory u ptr) \/
unchanged_around_bytes u z(w2n kb)32 \/unchanged_around_bytes u z(w2n(block_key_address bs))52) ->
forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior [S|[W|W]] ptr L H;rewrite <-(Prior ptr L H).
- apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->calls_here q f argv ->
prefix_call f=true ->Qz7e.entry_call u f argv bdy ls rt ->
evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->
P z /\(forall c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d ->
exists c' d',linked_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run (Sl & E & R & Cu & K).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(readable_storage_buffer_records_keep u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu Gl D B)
as(Rz & _ & _ & Kz & Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split.
+ split;[exact(PrefixSlab u z Sl Eff)|].
exact(conj(eq_trans(f_equal (fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(call_records_trans h u z tx msg R Rz)(conj Cz(fun addr A=>Kz addr(K addr A))))).
+ intros c d Lu.
assert(Tables:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
exact(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ (state_frame u) u eq_refl Pre)as(Pu & c & d & Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz & Lz).
exact(MoveQ z (state_frame z) eq_refl(conj Pz(Lz c d Lu))). }
split.
{ intros u site args At Here.
pose proof(sstore_before_warm h u Q site args (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls At Here)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as((_ & E & _ & Cu & _) & L).
exact(conj E(conj Cu L)). }
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move (state_frame u) u eq_refl Pre)as Pu.
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z (state_frame z) eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(Sl & E & R & Cu & K).
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as(_ & c & d & Rm & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(readable_storage_warm_records_keep en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Run)
as(Rz & _ & _ & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
split.
{ intros ptr Lo Hi;assert(LowPtr:88<=w2n ptr)by lia;rewrite <-(Sl ptr Lo Hi).
exact(storage_warm_word en z bs pl rows n bo arr tx log builder msg fence first ev v Mu Fr E (All q u Visit)
L Order (rt_same u en _ _ _ _ _ _ _ _ _ _ _ _ Rm eq_refl eq_refl eq_refl eq_refl) Run ptr
(or_intror(conj LowPtr Hi))). }
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ ProofBatch0096.Qz229e.warm_ev en z _ (proj1 Mu) Run)E)|].
refine(conj(call_records_trans h u z tx msg R (call_records_trans u en z tx msg (call_records_frame u en tx msg eq_refl) Rz))
(conj Cz _)).
intros addr A;exact(Kz addr(readable_block_frame u en bs addr eq_refl(K addr A))). }
intros x site args At Here.
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Whole At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(Sl & _ & Rx & Cx & Kx).
exact(conj Sl(conj Cx(conj Kx(conj Shape Rx)))).
Qed.

Theorem receipt_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,readable_block h bs addr ->readable_block x bs addr) /\site=original_phrase /\call_records h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
exact(proj2(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Ch)).
Qed.
End Qz2e6f.

Module Qz2e70.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import Qz2f5 Qz2f4 Qz1bf Qz46b Qz99a Qz1702 Qz99b Qz19d Qz7e Qz12f9 Qz5 Qz1d Qz9ae.
Import Qz1cb6 Qz160c Qz160b.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Lemma dispatch_witness_workspace input ctxt s0 k sys ws kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals sys)evm_key_name=Some(ValWord kb) ->
witness_cache_after_workspaces start ws /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws Key.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ C _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ sys Cs (proj2 ws_pointer_after_init) From))in Ws.
split.
2:{ destruct(key_before_world_at_tail input ctxt s0 k st D Visit)as(key & world & Named & Other & Room).
rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ sys Cs eq_refl From))in Key.
rewrite Named in Key;injection Key as <-;rewrite Other in Ws;injection Ws as <-;exact Room. }
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Visit)
as(hp & other & bs & item & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite Ws in Name;injection Name as <-;exact Work.
Qed.
End Qz2e70.

Module Qz2e71.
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
Import Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz1f39 Qzdb Qz1bf Qz1ba9 Qz12f9 Qz2e70 Qzf0b Qz9fd Qz1d Qz1657 Qz67b Qzdfe Qz9ec Qz7e.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* A relocated array can predate the current transaction or message.
   Only exclude the protected records and the block key workspace. *)
Definition cache_record_gaps (bs tx msg:word 64) item :=
forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\
segment_apart tx 72 c k /\segment_apart msg 176 c k.




(* Both storage opcodes use the same owned cache. The key buffer is
   installed once, independently of any later array relocations. *)
Definition receipt_cache_owner {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first :=
exists ws item,
cache_record_gaps bs tx msg item /\cache_placed s ws bs /\live_cache s ws item /\
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first).

Theorem receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
storage_key_order bs tx /\ exists ws item,
w2n ws<=w2n bs /\witness_cache_after_workspaces start ws /\
w2n kb+128<=w2n ws /\cache_record_gaps bs tx msg item /\cache_placed s ws bs /\
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
(forall b len,cache_regions ws item b len ->segment_apart b len bs 80).
Proof.
intros D start Site (ws & item & Loc & Placed & Cache & Group) Kb.
pose proof Group as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof Cache as(top & _ & _ & _ & _ & Name & (_ & Tab) & _ & Room & Ready).
destruct(dispatch_witness_workspace input ctxt s0 k s ws kb D Site Name Kb)as(Work & PW).
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(KeyLo & KeyHi).
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,cache_regions ws item b len ->
w2n ws<=w2n b /\(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b)).
{ intros b len [(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above s top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
split;[exact(conj KeyLo KeyHi)|].
assert(Low:w2n ws<=w2n bs)by lia.
exists ws,item;refine(conj Low(conj Work(conj PW(conj Loc(conj Placed _))))).
split.
- refine(cache_owned_return s ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
+ intros b len R;specialize(Band b len R);unfold segment_apart;lia.
- intros b len R;specialize(Band b len R);unfold segment_apart;lia.
Qed.
End Qz2e71.

Module Qz2e72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz2485 Qz1ef2 Qz1cc4 Qz2492 Qz1a59 Qz2132 Qz229e Qz2135 Qz2136 Qz1f16 Qz3 Qz2a5 Qzf16 Qz1710 Qze5 Qz1688 Qz12dd Qzf1e Qz17 Qzdfe Qz2ff Qz31f Qz50 Qz2e6f Qz18bb Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem reservations_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
forall x site args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
preserves_reservations h (set_locals ls(dec_clock x)) bs tx msg fence first.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache x site args ls Lex Here.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
preserves_reservations h u bs tx msg fence first).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z E (Name & R);split.
- rewrite(f_equal (@globals 64 _) E:globals z=globals u);exact Name.
- exact(preserve_reservations_trans h u z bs tx msg fence first R
(preserve_reservations_frame u z bs tx msg fence first E)). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Ru).
apply(Move z (state_frame z) eq_refl).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(prefix_effect h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E (All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[now rewrite G|].
refine(preserve_reservations_trans h u z bs tx msg fence first Ru _).
refine(buffer_reservations u z kb bs pl rows n bo arr tx log builder msg fence first
(Ru _ (proj1 Links)) Low Fit Order G D B _).
intros ptr Small A Z;destruct Eff as[S|[Early|Key]].
+ apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);change scratchStart with (w2n heap_limit) in H;lia.
+ exact(Early ptr A).
+ exact(Key ptr Z).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) u q argv Visit Call)as(_ & Cu & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls0(dec_clock u))in *.
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ ProofBatch0096.Qz229e.warm_ev en z _ (proj1 Mu) Run)E)|].
destruct(proj1(readable_storage_warm_trace en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Run))
as(e & t & top & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & Exit).
pose proof(buffer_reservations u e kb bs pl rows n bo arr tx log builder msg fence first
(Ru _ (proj1 Links)) Low Fit Order G D B (fun ptr _ _ Z=>W ptr Z))as PreE.
refine(preserve_reservations_trans h u z bs tx msg fence first Ru _).
refine(preserve_reservations_trans u e z bs tx msg fence first PreE _).
refine(preserve_reservations_trans e t z bs tx msg fence first _
(preserve_reservations_frame t z bs tx msg fence first Exit)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X (PreE _ (Ru _ (proj1 Links))) RX)as Tables.
apply(runtime_table_restriction t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(warm_query_owned e t bs tx msg fence first d top _ _ rv Ow BsR TxR MsgR Me Tables
(or_intror Slot) Tr H (or_intror Q) T K V Body)). }
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl (conj Ev (fun _ A=>A))) Whole Lex Here)as(End & _).
exact(proj2(Move (state_frame x) (set_locals ls(dec_clock x)) eq_refl End)).
Qed.
End Qz2e72.

Module Qz2e73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz22b1 Qz1a59 Qz22b3 Qz2122 Qz1d6e Qz2110 Qzdb Qz1 Qz1a85 Qzd57 Qz1622 Qz1639 Qz17 Qz50 Qz1607 Qz1618 Qz15f1 Qz1640 Qz9fd Qz1619 Qz1606 Qz1605 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem receipt_selection {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items in
mapped s ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\state_frame en=state_frame s /\mapped en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros R M Rs Before After Addr Key Table Run.
pose proof Rs as(reg & (count & Count & Cap & (hp & outer & registry & Eq & Grow & Id & Live & Ptr & Keys & Inner)
& Targets & _ & _ & _ & Cover) & Low).
subst address.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & _ & (Row & _) & Owned).
destruct(registered_storage_lookup s t hp outer registry target ret M Row Owned Table Addr Run)
as(en & fin & Frame & Exit & Loc & Body & Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(state_frame en));now rewrite Frame|].
split;[exact(rows_frame_step s en bs pl rows n bo arr tx prior log kb (table_address outer) builder msg fence first lo items Before After Frame Rs)|].
split;[unfold has_word;rewrite Loc by discriminate;exact Addr|].
split;[unfold has_word;rewrite Loc by discriminate;exact Key|].
split;[unfold has_word;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold selected_storage.
assert(J:journal_targets s log(w2n count)(known_journal_table s tx (table_address outer) registry)).
{ intros i I;destruct(Targets i I)as(tab & key & old & A & B & C & T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _ (conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal (@globals 64 _) Frame:globals en=globals s);exact Count.
- exact(transaction_directory_same_frame s en tx hp log kb outer registry Frame Live).
- change(journal_targets(state_frame en)log(w2n count)(known_journal_table(state_frame en)tx(table_address outer)registry));rewrite Frame;exact J.
- change(retained_journal_pointers(state_frame en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(retained_journal_keys(state_frame en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(inner_key_history(state_frame en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.

Theorem receipt_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros M R B L A Addr Key Table Pos Run.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
assert(Keep:gas_cell fin msg 32=gas_cell en msg 32).
{ refine(proj1(proj2(selected_records en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
Me Re Selected B L A Ad K T _ Update))).
destruct Pos as[Created|Pos];[left|now right].
exact(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created). }
unfold gas_cell in *;rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
End Qz2e73.

Module Qz2e74.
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
Import Qz22b1 Qz22b2 Qz1a59 Qz2b53 Qzdb Qz1 Qz1a85 Qzd57 Qz17 Qzefa Qz2e73 Qzf0b Qz67b Qz9fd Qz1606 Qz6b0 Qzd66 Qz889 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem receipt_storage_packet {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(created_key s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning s bs tx msg fence first X ->
(forall q,List.In q items ->apart_from X q) ->
forall base len watch,X base len ->w2n msg+176<=w2n base ->contained_word base len watch ->
memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(receipt_selection s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory en=memory s).
refine(selected_packet_words en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
(preserve_reservations_frame s en bs tx msg fence first Entry X RX) Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ destruct RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _);right;lia. }
intro Miss.
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(created_outer_query en bs tx msg fence first hp outer target
(created_key_keep s en bs tx msg fence first target
(preserve_reservations_frame s en bs tx msg fence first Entry) Created) (proj2 Slot) H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(preserve_reservations_frame s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:table_bytes outer=20).
{ destruct(row_binding_member _ _ _ _ (Build_record_table 32 20 24 8) Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:table_address outer=table_address q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(gas_cell en tx 32=Word(table_address q))in Sq;congruence).
rewrite(reusable_address_unique en hp top outer q (proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qz2e74.

Module Qz2e75.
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
Import Qz22b1 Qz2b51 Qz29a7 Qz1a59 Qz1d6e Qz2110 Qz3 Qz1 Qz16f6 Qz436 Qz1a85 Qz22 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz115a Qz50 Qz2e74 Qz1a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Definition receipt_write_packet_layout {F}(s:state 64 F)msg watch:=
exists bs pl rows n bo arr tx log builder fence first target kb X base len,
runtime_tables_owning s bs tx msg fence first X /\X base len /\w2n msg+176<=w2n base /\contained_word base len watch /\
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
has_word s(strlit "addr")target /\has_word s(strlit "key")kb /\
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(function_body guestFn_get_account_optional)account ->
state_frame account=state_frame s ->has_word account(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->
exists prior address lo items,(forall q,List.In q items ->apart_from X q) /\
floored_rows after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem set_storage_packet input ctxt s0 k lower s t msg watch ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
receipt_write_packet_layout s msg watch ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t watch=memory s watch.
Proof.
intros D start Visit U P (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & target & kb & X & base & len & RT & Own & High & Cell &
Tables & Sponge & B & L & Addr & Key & Route & Post) Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
destruct(Post account after v At Entry Arg Read)as(prior & address & lo & items & Away & Ra).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Both:packet_reservations account after bs tx msg fence first (fun _ _=>True) /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
pose proof(resident_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Kp Kb Arg Ta)as Pass.
split;[exact Pass|left].
apply(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame)).
exact(created_key_keep account after bs tx msg fence first target (fun Y R=>proj1(Pass Y R)) Ca).
- split;[|right;exact Pos].
exact(optional_packet (fun _ _=>True) input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1a3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Ta). }
destruct Both as(Pass & Pos).
destruct(Pass X (preserve_reservations_frame s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
rewrite(f_equal (@memory _ _) Exit:memory t=memory fin),<-(f_equal (@memory _ _) Entry:memory account=memory s),
<-(Keep base len watch Own I High Cell),<-(f_equal (@memory _ _) Frame:memory en=memory after).
exact(receipt_storage_packet en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X
Me Re B L Ad K Ox Pos Tail (preserve_reservations_frame after en _ _ _ _ _ Frame X RaX)
Away base len watch Own High Cell).
Qed.
End Qz2e75.

Module Qz2e76.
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
Import Qzd6b Qzdb Qz3 Qz1bf9 Qz1 Qz46 Qzd57 Qzdd9 Qz17 Qz2ff Qz7e Qz50 Qz18a1 Qzdeb Qzddf Qzefd Qz17a3 Qzd6c Qzf0b Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qz4b.
Import Qz9ec.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\w2n msg+176<=w2n b /\contained_word b len addr.

(* Shared by relocated packets and older cache arrays on either side of the journal. *)
Definition journal_word {F}(s:state 64 F)bs tx log msg fence first addr:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\(w2n msg+176<=w2n b \/
(w2n(block_key_address bs)+64<=w2n b /\segment_apart log journal_bytes b len)) /\
contained_word b len addr.

Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp stop log ->
journal_word s bs tx log msg fence first addr ->
journal_word t bs tx log msg fence first addr /\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W (owns & b & len & Rt & O & L & Cell).
pose proof(combine_runtime_regions s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists (fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+ exact(reserved_tables_across_journal s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg) Bs Ts Dom Byte (fun a K A=>W a (or_introl K) A)).
+ exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & Gap & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold contained_word in Cell;apply W;[left;lia|].
destruct L as[L|(_ & [A|A])];lia.
Qed.

Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
journal_word s bs tx log msg fence first addr ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns & base & len & R & Own & Above & Cell) Member Field M T Body.
pose proof R as(hp & old & fresh & warm & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready & Apart).
destruct(Bounds _ _ Own)as(Lo & Size & End).
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma packet_jset {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity) Domain Byte Frame Item)as(Next & Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)addr=memory s addr);rewrite End.
exact(eq_trans (packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) Keep).
Qed.

Lemma packet_jdel {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & Stop & Al & Span & Bs & Ts & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(state_frame t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next & Keep).
exact(eq_trans (packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval)) Keep).
Qed.
End Qz2e76.

Module Qz2e77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2e6e Qz9f7 Qze5 Qz889 Qzded.
Import Qzd6b Qz464 Qz1cc2 Qz6b5 Qzdb Qz3 Qz16f3 Qz1 Qzfb8 Qz16f6 Qz1a9d Qz16f1 Qz1710 Qz46 Qz1688 Qz17 Qzdfe Qz2ff Qz1686 Qz1242 Qz31f Qz7e Qz51 Qzd78 Qze51 Qzefd Qz1684 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qzf76 Qz13ac Qz100d Qz9ec Qz6b7 Qz6b0 Qz162 Qzca Qzd66 Qz4b.
Import Qzf0b Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Definition word_mark_state {F}(s:state 64 F)(watch:word 64):=
exists hp bs q,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
gas_cell s bs 72=Word(table_address q) /\table_stride q=24 /\
(exists base len,88<=w2n base /\24<=len /\w2n base+len<=w2n hp /\
contained_word base len watch /\
table_outside_segment base len (table_address q) (array_keys(table_arrays_at q)) (array_nodes(table_arrays_at q))
(array_order(table_arrays_at q)) (array_capacity(table_arrays_at q)) (table_stride q)) /\
reusable_instance_ready s hp q.




Definition mark_word_owned {F}(s:state 64 F)bs tx msg fence first addr:=
exists owns base len,runtime_tables_owning s bs tx msg fence first owns /\
owns bs 80 /\owns base len /\contained_word base len addr.

Lemma root_mark_word {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mark_word_owned s bs tx msg fence first (msg+n2w 32)%w.
Proof.
intros R;pose proof R as(hp & _ & _ & _ & _ & _ & _ & _ & _ & FM & MF & FH & _).
exists (message_table_regions bs pl rows n bo arr tx log builder fence first),fence,(w2n first-w2n fence).
split;[exact R|split;[left;left;left;auto|split;[right;auto|]]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma receipt_read_mark_after_tx_set {F}(s t:state 64 F)bs tx msg fence first tab key value ret addr:
mark_word_owned s bs tx msg fence first addr ->
gas_cell s tx 24=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
word_mark_state t addr /\memory t addr=memory s addr.
Proof.
intros (owns & firstB & sizeB & (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) & Block & Region & AtAddr)
Slot M T K V Run.
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
destruct(row_binding_member _ _ _ _ (Build_record_table 24 52 56 32) Tx ltac:(right;right;now left))
as(us & r & vs & Er & (_ & Cell) & _).
change(gas_cell s tx 24=Word(table_address r))in Cell;rewrite Cell in Slot;injection Slot as <-.
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:table_address r<>table_address q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite <-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready & Apart).
destruct(Items q Q)as((Low & Width & Wide & Rep) & Clear).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(Keys & stop & P & _ & Grow & Cap).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as Keep.
destruct(Bounds _ _ Region)as(LoB & SzB & EndB).
split.
2:{ exact(Keep firstB sizeB addr LoB SzB EndB (proj1(apart_as_segments _ _)Apart _ _ Region) AtAddr). }
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite (Keys _ (or_introl eq_refl : List.In(strlit "bs")setter_layout_keys));exact Bs|].
split.
- destruct(Bounds _ _ Block)as(A & B & C).
unfold gas_cell in *;rewrite(Keep bs 80 _ A B C (proj1(apart_as_segments _ _)Apart bs 80 Block));[exact Field|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split].
{ exists firstB,sizeB;split;[exact LoB|split;[exact SzB|split;[lia|exact(conj AtAddr (proj1(apart_as_segments _ _)Clear _ _ Region))]]]. }
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(reusable_contents_frame s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low Wide base len Seg)as(L & Len & Top).
exact(Keep base len cell L Len Top(proj1(apart_as_segments _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.

Local Example receipt_mark_shapes:sget(Qz1242.params(strlit "htab_set"))(strlit "key")=Some One /\
sget(Qz1242.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.

Lemma receipt_read_mark_transfer {F} {watch:word 64}(s t:state 64 F):
word_mark_state s watch ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->word_mark_state t watch.
Proof.
intros(hp & bs & q & H & L & B & G & Str & Region & Low & Width & Wide & Rep) Mem Gl D End.
exists hp,bs,q;unfold heap_ptr_at,gas_cell in *;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|split;[exact Region|]]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame s t hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str D End _).
intros;now rewrite Mem.
Qed.

Lemma tx_mark_word {F}(x z:state 64 F)bs tx msg fence first addr:
mapped x ->mark_word_owned x bs tx msg fence first addr ->
evaluate(gs_head_set,x)=(None,z) ->word_mark_state z addr /\memory z addr=memory x addr.
Proof.
intros M R Run.
pose proof R as(owns & base & len & RT & Block & Region & Cell).
pose proof RT as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(call_none _ _ x z Run)as(b & ls & rt & v & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "ts") tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab & T & Slot).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1710.hset_lookup)as ->.
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 receipt_mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 receipt_mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
set(en:=set_locals ls(dec_clock x)).
assert(Re:mark_word_owned en bs tx msg fence first addr).
{ exists owns,base,len;exact(conj(preserve_reservations_frame x en bs tx msg fence first eq_refl owns RT)
(conj Block(conj Region Cell))). }
destruct(receipt_read_mark_after_tx_set en y bs tx msg fence first tab key value v addr
Re Slot M T K V Body)as(State & Keep).
split;[exact(receipt_read_mark_transfer y (set_locals(locals x)y) State eq_refl eq_refl eq_refl eq_refl)|exact Keep].
Qed.

Lemma pre_state_mark_word {F} {watch:word 64}(x z:state 64 F) v:
mapped x ->word_mark_state x watch ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros M (hp & bs & q & H & L & Bs & Cell & Str & (base & len & Lo & Sz & Top & Own & Clear) & Ready) Run.
cbn[function_body guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(ret_const _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b & ls & rt & rv & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "bs") bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab & T & Slot).
rewrite Cell in Slot;injection Slot as <-.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1710.hset_lookup)as ->.
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 receipt_mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 receipt_mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
destruct Ready as(Low & Width & Wide & Rep).
assert(R:reusable_instance_ready (set_locals ls(dec_clock x)) hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame x (set_locals ls(dec_clock x)) hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(reusable_set_segment (set_locals ls(dec_clock x)) y hp q key value rv R H L M T K V Body base len _ Lo Sz Top Clear Own).
Qed.




Lemma receipt_reader_mark_step {F} {watch:word 64}(x y:state 64 F) p:
code x=guest_table ->word_mark_state x watch ->read_only(arithmetic_reader 8)p=true ->
evaluate(p,x)=(None,y) ->code y=guest_table /\word_mark_state y watch.
Proof.
intros C Ready Check Run.
pose proof(read_only_sound _ (arithmetic_reader_sound 8) p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(receipt_read_mark_transfer x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma assigned_receipt_reader_mark_step {F} {watch:word 64}(x y:state 64 F) dst args:
code x=guest_table ->word_mark_state x watch ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->
code y=guest_table /\word_mark_state y watch.
Proof.
intros C Ready Run.
destruct(assignment_call _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & A & L & E & ->).
rewrite C in L.
pose proof(arithmetic_reader_sound 8 (strlit "stor_lookup") ltac:(vm_compute;reflexivity) vs pc ls sh L
(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(receipt_read_mark_transfer x (set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma suffix_mark_word {F}(u y:state 64 F)addr p args:
code u=guest_table ->word_mark_state u addr ->
lreach read_storage_suffix u p y ->calls_here p(strlit "record_pre_state_read")args ->
word_mark_state y addr.
Proof.
intros Cu U L Here;cbn[read_storage_suffix read_storage_body function_body guestFn_get_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Body2 & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(Qz16f6.reader_entry u z2 (strlit "stor_lookup") _ _ _ _ _ Cu ltac:(vm_compute;reflexivity) En2 Body2)as(Me & Gl & D & B & C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(receipt_read_mark_transfer u x2 U Me Gl D B)as U2.
change(code x2=guest_table)in C.
do 3 (apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(next & Run & L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity|
match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(assigned_receipt_reader_mark_step _ _ _ _ C U2 Run)as(C' & U') |evaluate(?prog,_)=_=>destruct(receipt_reader_mark_step _ _ prog C U2 ltac:(vm_compute;reflexivity) Run)as(C' & U')end;
clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(seq_head_call _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> & _).
exact U2.
Qed.
End Qz2e77.

Module Qz2e78.
Import Qzd6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1cbe Qz16f4 Qz100d Qz31f Qz945 Qz944 Qz45b Qz9ec Qz6b7 Qzdfe Qz1242 Qz7e Qz3 Qz17 Qzd6c Qz6b0 Qz5 Qzd57.
Import Qz2485 Qzf0b Qz1a59 Qz2e76 Qz67b Qza4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import Qz1cbf Qz1710 Qz8c Qz12b9 Qz3c.
Import ListNotations.


Import Qz1cc0 Qz2ff Qz1571 Qz16ee Qz17e Qz4b Qze51 Qz1688 Qz13ac Qz16f8 Qz16f6 Qze5 Qzf0a Qzd62.


Import Qz51 Qz1cc1 Qz1ba1 Qz466 Qz1233 Qz464 Qz45f Qz1a3 Qz2a5 Qz390.

Import Qz2e77 Qz1cc2 Qz1d87 Qzdb Qz16f3 Qz50 Qz46 Qzdea Qz170f.
Definition world_read_word {F}(s:state 64 F)(watch:word 64):=
forall site x args b ls rt z v,
lreach read_storage_body s site x ->calls_here site(strlit "ws_get_storage")args ->
Qz7e.entry_call x(strlit "ws_get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Definition world_read_recipient {F}(s:state 64 F)(msg:word 64):=world_read_word s (msg+n2w 32)%w.


Lemma storage_suffix_word {F}(s mid last:state 64 F) watch ret:
mapped s ->word_mark_state mid watch ->
world_read_word s watch ->lreach read_storage_body s read_storage_suffix mid ->
evaluate(read_storage_suffix,mid)=(Some(panSem.Return ret),last) ->
memory last watch=memory mid watch.
Proof.
intros M State World Reach Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>memory x watch=memory mid watch).
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H;unfold P;rewrite(f_equal fst D:memory y=memory x);exact H. }
refine(checked_lexical_exit read_storage_suffix mid P Same storage_read_allow _ Mm storage_read_checked
_ last eq_refl Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow.
assert(Full:lreach read_storage_body s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(lreach_code _ _ _ _ (proj1 M)Full)as C.
unfold storage_read_allow in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/storage_reader_writer f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
unfold P in H|-*;rewrite <-H.
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:evm_quiet_fn f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Writer as[->| ->];[|exact(World site x args b ls rt z v Full Here En Body)].
pose proof(suffix_mark_word mid x watch site args (proj1 Mm) State At Here)as Q.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Full))as Mx.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
exact(pre_state_mark_word (set_locals ls(dec_clock x))z v Mx
(receipt_read_mark_transfer x (set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body).
Qed.

Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n(block_key_address bs)+52<=w2n watch ->
(forall x,runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->
unchanged_around_bytes s x (w2n(block_key_address bs))52 ->mark_word_owned x bs tx msg fence first watch) ->
world_read_word s watch ->
evaluate(read_storage_body,s)=(Some(panSem.Return ret),t) ->
memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ ret (lr0 _ _) Run)
as(b & ls & rt & v & z & last & En & Body & L & Post & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En skc_lookup)as ->.
pose proof(rt_same s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(returning_storage_key_keeps_runtime_tables (set_locals ls(dec_clock s)) z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M) Sk Order Rc Body)as Rz.
destruct(storage_key_range (set_locals ls(dec_clock s)) z _ v (proj1 M) Sk Fit Body)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in *.
pose proof(rt_same z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid & Mark & End).
destruct(tx_mark_word x mid bs tx msg fence first watch Mx (Arm x Rx G D B Words) Mark)as(State & Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World
(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_intror Above)).
Qed.

Theorem storage_read_recipient {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
world_read_recipient s msg ->
evaluate(read_storage_body,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros M R Sk Order World Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first (msg+n2w 32)%w ret
M R Sk Order _ _ World Run).
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct Order;lia.
- intros x Rx _ _ _ _;exact(root_mark_word x _ _ _ _ _ _ _ _ _ _ _ _ Rx).
Qed.

Theorem storage_read_packet_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
216<=w2n bs ->packet_word s bs tx msg fence first watch ->
world_read_word s watch ->evaluate(read_storage_body,s)=(Some(panSem.Return ret),t) ->
memory t watch=memory s watch.
Proof.
intros M R Sk Order Floor (owns & base & len & RT & Own & High & Cell) World Run.
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first watch ret M R Sk Order _ _ World Run).
- destruct R as(hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
destruct Order;unfold contained_word in Cell;lia.
- intros x Rx G D B W.
pose proof(buffer_reservations s x (n2w 88) bs pl rows n bo arr tx log builder msg fence first R
(N.le_refl 88) Floor Order G D B (fun p _ _ H=>W p H) owns RT)as RTx.
set(base_regions:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exists (fun p n=>base_regions p n \/owns p n),base,len.
split;[exact(join_reservations x bs tx msg fence first base_regions owns Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
Qed.
End Qz2e78.

Module Qz2e79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzfdf Qz1452 Qz3 Qz2f5 Qz165d Qz2e61 Qz437 Qz436 Qz1bf Qz22 Qz39b Qz97e Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz19d Qz63b Qz7e Qz12f9 Qzefd Qz1a3 Qz890 Qz5 Qz67b Qz9fd Qz1d Qz144c Qz1451 Qz1454 Qz1d85 Qz144b Qz1450 Qz634 Qz63d Qz162 Qz4b Qzc31 Qzaea.
Import Qz5f7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Local Example suffix_keeps_nibble : keeps_key nibble_key after_mpt_calls body=true.
Proof. vm_compute; reflexivity. Qed.
Theorem dispatch_storage_word input ctxt s0 k sys s entry t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->reached body s cache_reader_body entry ->
evaluate(cache_reader_body,entry)=(Some(panSem.Return rv),t) ->lower<=clock(snd(evaluate(body,s))) ->
memory t a=memory entry a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Enter Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory entry a)) index_query_leaf 14 cache_reader_body C _ ltac:(vm_compute;reflexivity) entry t rv Enter Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory entry a);change(memory en a=memory entry a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) K Low Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.

Theorem dispatch_cache_owned input ctxt s0 k sys s hp ws item lower X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->witness_cache_after_workspaces start ws ->
witness_storage_cache s hp ws item ->apart_from X item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->storage_cache_sites s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(initialized_decoder_cache_sites start s X lower M (declaration_base _ _ _ D) U Pair Root Cut(path_mapped _ _ _ _ M Root) _).
intros cache Path.
destruct(dispatch_cache_entries input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h & P & C).
exists ws,(table_address item);split;[pose proof(proj1 Work);change(w2n sponge_frontier)with 2701132496 in *;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End Qz2e79.

Module Qz2e7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1eed Qz1cc2 Qz2e60 Qz1247 Qz16f1 Qz436 Qz1bf Qz46 Qz1688 Qz60f Qz13d7 Qz19d Qz31f Qz7e Qz9ff Qz12f9 Qz2e78 Qz2e79 Qz1a3 Qz5 Qz67b Qz9fd Qz100d Qz1d Qz1d85 Qz162 Qz4b Qzc31.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Local Example world_unique:List.filter world_mark(subs read_storage_body)=[after_storage_mark].
Proof. vm_compute;reflexivity. Qed.

Definition recipient_region(msg b:word 64)(n:N):=b=msg /\n=176.
Definition recipient_cache {F}(start s:state 64 F)(msg:word 64):=
exists ws item hp,witness_cache_after_workspaces start ws /\
heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\witness_storage_cache s hp ws item /\
w2n ws<=w2n msg /\w2n msg+176<=w2n hp /\apart_from(recipient_region msg)item.

Import Qzdb Qz1cc0 Qz1da4.

Definition watched_region(base:word 64)(len:N)(b:word 64)(n:N):=b=base /\n=len.
Definition watched_cache {F}(start s:state 64 F)base len watch:=
contained_word base len watch /\24<=len /\
exists ws item hp,witness_cache_after_workspaces start ws /\
heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\witness_storage_cache s hp ws item /\
w2n ws<=w2n base /\w2n base+len<=w2n hp /\apart_from(watched_region base len)item.

Lemma watched_recipient {F}(start x:state 64 F) msg:recipient_cache start x msg ->
watched_cache start x msg 176 (msg+n2w 32)%w.
Proof.
intros R;split;[|split;[lia|exact R]].
destruct R as(ws & item & hp & _ & _ & _ & _ & _ & Top & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->watched_cache start x base len watch ->
Qz7e.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")] b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(path_code Qz1d.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached after_storage_mark x cache_reader_body(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell & Size & ws & item & hp & Work & H & Hi & Ready & Lo & Top & Apart).
pose proof Work as(Floor & _ & _ & nib & K & Nk).
pose proof(dispatch_nibble_origin input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(after_storage_mark,x))))by exact(N.le_trans _ _ _ Cut (reached_return_time _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as [A B].
refine(dispatch_storage_word input ctxt s0 k sys x (set_locals ls(dec_clock x)) z v nib hp watch lower (watched_region base len)
D Sys Here U P H Hi (eq_trans Key K) ltac:(lia) ltac:(lia) _ _ Enter Run Time).
- exists base,len;change(w2n sponge_frontier)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[lia|exact(conj Size Top)].
- exact(dispatch_cache_owned input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.




Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->watched_cache start x base len watch ->
evaluate(after_storage_mark,x)=(Some(panSem.Return val),t) ->
memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")
[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(lexical_binding_return _ x x t _ _ _ _ _ val (lr0 _ _) Run)
as(b & ls & rt & v & z & last & En & Body & _ & End & ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.

Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(forall x,lreach read_storage_body s after_storage_mark x ->watched_cache start x base len watch) ->
world_read_word s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=after_storage_mark).
{ assert(In:List.In p(List.filter world_mark(subs read_storage_body))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[calls_here is_call_to]in Call|-*;try contradiction;
destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Here.
destruct Call as(_ & Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut (Cache x L) En Run).
Qed.
Theorem dispatch_world_recipient input ctxt s0 k lower sys s msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(forall x,lreach read_storage_body s after_storage_mark x ->recipient_cache start x msg) ->
world_read_recipient s msg.
Proof.
intros D start Sys At U P Cut Cache.
exact(dispatch_world_word input ctxt s0 k lower sys s msg 176 (msg+n2w 32)%w D Sys At U P Cut
(fun x L=>watched_recipient _ _ _ (Cache x L))).
Qed.
End Qz2e7a.

Module Qz2e7b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5dc Qz3 Qz2f4 Qz5da Qz5dd Qz78e Qz13d7 Qz31f Qz7e Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import SourceSemantics Parameters.
Import list.
Import Qz2107 Qz1cc2 Qz1cc4 Qz1cc3 Qz1cba Qz2e78 Qz2e7a Qz1bf Qz60f Qz1d Qz12f9 Qz9fd Qzdfe Qz6b7 Qz9ec Qzdb Qz17 Qz22 Qz2ff Qz1a3 Qz100d Qzd6c Qz11fa.
Import ListNotations.

Theorem current_witness_floor {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached read_storage_body s after_storage_mark en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init read_storage_body=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor read_storage_body s (w2n hp) C _ witness_read_mark witness_read_excluded
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Import Qz67b Qz2e76 Qzf0b Qz46.
Import lemmas.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
contained_word base len watch ->24<=len ->(forall hp,heap_ptr_at c hp ->w2n base+len<=w2n hp) ->
world_read_word c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & Key & _ & hp & o & f & w & R & _).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(cache_at_world_call c y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] M Key
(cache_prefix_reads c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache) Sk Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Ready).
destruct R as(H & _ & Lim & _ & _ & _ & Size & First & _).
destruct(current_witness_floor c y hp (proj1 M) H Lim (lreach_reached _ _ _ _ Inside))as(top & Ptr & Grow & Max).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.

Theorem current_recipient input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->apart_from(recipient_region msg)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
gas_cell t msg 32=gas_cell c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & Key & _ & hp & o & f & w & R & _).
refine(storage_read_recipient c t bs pl rows n bo arr tx log builder msg fence first v
M (ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R)))) Sk Order _ Run).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
msg 176 (msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache Sk Order _ ltac:(lia) _).
- destruct R as(_ & _ & _ & _ & _ & _ & Size & First & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr & _ & _ & _ & _ & _ & Size & First & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;lia.
Qed.

Theorem current_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
216<=w2n bs ->runtime_tables_owning c bs tx msg fence first X ->
X base len ->w2n msg+176<=w2n base ->contained_word base len watch ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
refine(storage_read_packet_word c t bs pl rows n bo arr tx log builder msg fence first watch v M
(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R)))) Sk Order Floor _ _ Run).
- exists X,base,len;exact(conj RT(conj Own(conj High Cell))).
- destruct RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End Qz2e7b.

Module Qz2e7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz1ef2 Qz1cc4 Qz20dd Qz1f22 Qz6b5 Qzdb Qz3 Qz1 Qz1bf Qz46 Qz22 Qz17 Qz1aa8 Qz1aaa Qz2ff Qz60f Qz7e Qz12f9 Qz2e77 Qz2e7a Qz1a3 Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz162 Qzd66.
Import Qz248f Qz2490.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Import Qz1a59 Qzc77.
Lemma word_mark_runtime {F}(s:state 64 F)bs tx msg fence first watch:
mark_word_owned s bs tx msg fence first watch ->word_mark_state s watch.
Proof.
intros(X & base & len & RT & _ & Own & Cell).
destruct RT as(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds).
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready & Clear).
exists hp,bs,q;refine(conj H(conj Lim(conj Bs(conj Field(conj Str(conj _ Ready)))))).
destruct(Bounds _ _ Own)as(A & B & C).
exists base,len;exact(conj A(conj B(conj C(conj Cell(proj1(apart_as_segments _ _)Clear _ _ Own))))).
Qed.

Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
mark_word_owned c bs tx msg fence first watch ->
contained_word base len watch ->24<=len ->(forall hp,heap_ptr_at c hp ->w2n base+len<=w2n hp) ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(original_read_split _ c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- now rewrite(f_equal (@memory 64 _) Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cm (readable_block_frame c mark bs addr Entry Key) Mk K Write)as Ck.
destruct Cm as(_ & _ & _ & hm & o & f & w & R & _).
assert(OwnM:mark_word_owned mark bs tx msg fence first watch).
{ destruct Own as(X & b & n0 & RT & Block & Region & Part).
exists X,b,n0;exact(conj(preserve_reservations_frame c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(pre_state_mark_word mark marked value Mk
(word_mark_runtime mark bs tx msg fence first watch OwnM) Write)as Keep.
pose proof R as(Ptr & _ & Max & _).
assert(Hc:heap_ptr_at c hm).
{ unfold heap_ptr_at in Ptr;rewrite(f_equal (@globals 64 _) Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(returning_marked_heap_floor (function_body guestFn_record_pre_state_read) mark marked(w2n hm)value
(proj1 Mk) eq_refl eq_refl eq_refl (ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max))) Write)as(mid & Hp & Span).
destruct(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as((hp & H & _ & Lim & _ & WC) & _ & _ & top & _ & _ & _ & (H1 & _ & _ & _ & _ & _ & Size & End & _) & _).
unfold heap_ptr_at in H,H1;rewrite H in H1;injection H1 as <-.
assert(EqTop:hp=mid).
{ unfold heap_ptr_at in H;rewrite(f_equal (@globals 64 _) Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys
(reached_trans _ _ _ _ _ _ At AtWitness) U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last,
(f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.

Theorem original_recipient input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->apart_from(recipient_region msg)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
gas_cell t msg 32=gas_cell c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Key Addr Run.
pose proof Cache as(Live & Kg & Kg2 & hp & o & f & w & R & Ap).
assert(Rt:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first).
{ exists hp,o,f,w;exact R. }
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb msg 176 (msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache
(root_mark_word c _ _ _ _ _ _ _ _ _ _ _ _ Rt) _ ltac:(lia) _ Key Addr Run).
- destruct R as(_ & _ & _ & _ & _ & _ & Size & First & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr & _ & _ & _ & _ & _ & Size & First & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;lia.
Qed.

Import Qzf0b.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning c bs tx msg fence first X ->X base len ->contained_word base len watch ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
pose proof RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(B:runtime_tables_owning c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists (fun p n=>Y p n \/X p n),base,len.
split;[exact(join_reservations c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End Qz2e7c.

Module Qz2e7d.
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
Import SourceSemantics.

Import Base.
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
Import SourceSemantics.

Import Base.
Import Qz464 Qz1bbd Qzdff Qz3 Qz2e57 Qz46 Qze5 Qz4d Qz4c Qz2bf Qz45f Qz195d Qz1f26 Qz1f25 Qz1f28 Qz1c15 Qz17 Qz2ff Qz31f Qz51 Qz1233 Qz5 Qz100d.
Import Qz1b14 Qz2e58 Qz1ca7 Qz48b Qz1a2 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition store_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
Definition refund96(p:prog 64):bool:=match p with panLang.Store a e=>slot_write[96]a e |_=>false end.
Lemma store_checked:checked_extra_effects refund96(create_direct store_writers)(function_body guestFn_op_sstore)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz2e67 Qz1bed.

Definition store_watch (ev addr:word 64):=addr=(ev+n2w 112)%w \/w2n addr+8<=scratchStart.

Lemma store_watch_away ev addr:
frame_record ev ->store_watch ev addr ->forall i,i<=192 ->i<>112 ->addr<>(ev+n2w i)%w.
Proof.
intros(Floor & Top & _) W i B Ne Eq;change scratchEnd with 2965299200 in Top.
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct W as[->|Low].
- apply(f_equal (@w2n 64))in Eq;rewrite !E in Eq by lia;lia.
- rewrite Eq,E in Low by lia;lia.
Qed.

Lemma refund96_keep {F}(x z o:state 64 F) ev rec a e r addr:
store_watch ev addr ->slot_write[96]a e=true ->frame_record ev ->w2n rec+104<=w2n ev ->
qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->launch_flow r ->qbb o ev rec z /\memory z addr=memory x addr.
Proof.
intros Watch Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
split.
2:{ apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
apply(store_watch_away ev addr Fe Watch);cbn in In;intuition lia. }
clear addr Watch.
apply(qbb_write x z o ev rec Fe Gap(proj2(store_keeps_bindings _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Definition store_field {F}(o:state 64 F) ev rec addr(x:state 64 F):=
qbb o ev rec x /\memory x addr=memory o addr.

Lemma store_field_keep {F}(s t o:state 64 F) ev rec stmt r writers addr:
store_watch ev addr ->checked_extra_effects refund96(create_direct writers) stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s(store_field o ev rec addr)site f args) ->
store_field o ev rec addr s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->store_field o ev rec addr t.
Proof.
intros Watch Check M Fr Gap W Qs Run Flow.
set(Q:=store_field o ev rec addr).
assert(Data:forall x y,memory_globals y=memory_globals x ->Q x ->Q y)
by(intros x y Eq (B & Ptr);split;[exact(qbb_data o x y ev rec Eq B)|rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr]).
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w).
{ intros i I;apply(store_watch_away ev addr Fr Watch);cbn in I;intuition lia. }
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,writes_or_reads(create_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold create_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
assert(Keep:kept_class ev rec addr /\cellP x ev rec addr(memory x addr)).
{ destruct Watch as[->|Low].
- destruct(target_slot x ev rec Fr Gap (proj1(proj1 Ix)))as(A & _ & Bx);exact(conj A Bx).
- destruct(below_slot x ev rec addr Fr Gap (proj1(proj1 Ix)) Low)as(A & _ & Bx);exact(conj A Bx). }
destruct Keep as(Clear & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ s ev rec _ _ M Fr Gap Clear site f args Se Here x b ls rt r0 z At Sx En Body Fl)))Ptr).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(charge_inv_q stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite <-Ptr;exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(credit_inv_light stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.credit_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite <-Ptr;exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ [strlit "min"] r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q Data (fun p=>refund96 p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
destruct(refund96_keep x z o ev rec _ _ r0 addr Watch Sp Fr Gap (proj1 Ix) Body Fl)as(Qz & Ptr).
exact(conj Qz(eq_trans Ptr(proj2 Ix))).
Qed.

Definition store_observation {F}(o:state 64 F) ev rec(x:state 64 F):=
qbb o ev rec x /\gas_cell x ev 112=gas_cell o ev 112.
End Qz2e7d.

Module Qz2e7e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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
Import Qz472 Qz216a Qz1d95 Qz109f Qz11a8 Qz3 Qz1 Qz206e Qz1403 Qz13d6 Qz13ce Qz1710 Qz1bf Qze5 Qz1cb1 Qz113c Qz1f29 Qz1688 Qz45b Qz1017 Qz1f25 Qz1f28 Qz17 Qz946 Qz944 Qz90 Qz945 Qz31f Qz7e Qz50 Qz1919 Qz5 Qz1cd2 Qz100d Qz9ec Qz6b7 Qz2e7d.
Import Qz2e59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem store_dispatch_handler {F}(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
(forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->mapped h ->qbb s ev rec h ->
forall u r,evaluate(function_body guestFn_op_sstore,h)=(r,u) ->Qz45b.finish_or_error r ->qbb s ev rec u) ->
evaluate(frame_dispatch_call,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Fetch M Fe Gap Sx Bf WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w 85)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 85))(strlit "op")(n2w 85)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(frame_call_split s t ev rec(n2w 85)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_ & Bad & _)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(o,t') ->
state_frame z=state_frame t' ->Qz45b.finish_or_error o ->bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
pose proof(qbb_frame s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(qbb_frame s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B & P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w 85)) z 85 _ _ rv sstore_route sstore_fn(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w 85)) z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.

Definition table_store_frames {F}(s h:state 64 F) ev rec lower:=
forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall k,List.In k Qz1cb1.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).


Import Qz46.
Definition store_table_word {F}(s h:state 64 F) ev rec lower (watch:word 64):=
forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
memory z watch=memory x watch.

Theorem store_light_word {F}(s h t:state 64 F) ev rec kb bs lower r watch:
store_watch ev watch ->w2n kb+32<=w2n watch ->w2n(block_key_address bs)+52<=w2n watch ->
store_table_word s h ev rec lower watch ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
store_field s ev rec watch h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->store_field s ev rec watch t.
Proof.
intros Watch KLow SLow Extra M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(store_field_keep h t s ev rec _ r store_writers watch Watch store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold store_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
split;[|exact(eq_trans(Words watch(or_intror KLow))Ptr)].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|exact(eq_trans(Words watch(or_intror SLow))Ptr)].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f storage_table_writers)by(unfold storage_table_writers;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G & Words).
split;[exact(high_keys_banks s x z ev rec Fr Gap G Words (proj1 W)(proj2 W))|].
exact(eq_trans(Extra site f args x b ls rt v z In At Here W En Body ltac:(lia))Ptr).
Qed.

Theorem store_light {F}(s h t:state 64 F) ev rec kb bs lower r:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
store_observation s ev rec h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->store_observation s ev rec t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
pose proof(executing_stack_floor h ev rec(proj1(proj1(proj1 Live))))as Floor.
assert(High:w2n rec<=w2n(ev+n2w 112)%w).
{ pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(store_light_word s h t ev rec kb bs lower r (ev+n2w 112)%w (or_introl eq_refl)
ltac:(lia) ltac:(lia) _ M Fr Gap Kb Fit Fits All Frames Live Run Good Time).
intros site f args x body ls rt v z In At Here Q En Body Bound.
exact(proj2(Frames site f args x body ls rt v z In At Here Q En Body Bound) _ High).
Qed.
End Qz2e7e.

Module Qz2e7f.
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
Import Qz2a0 Qz6b1 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz400 Qz5f Qz72.
Import Qz9cd Qz9e5 Qz9cc Qz436 Qz2ff.
Import Qz9e6 Qzc17 Qz5ea.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz99b Qz46b Qz9e2 Qz46c Qz2a0.
Import alignment.
Import Qz1701 Qz160c Qz160d Qz160b Qz1702 Qz1bf Qzca7 Qzca8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1ba7 Qz1ba8 Qzced Qzd57 Qzd59 Qz9ec Qz1502 Qzdfe.
Import Qz162 Qz2212 Qz2e5e.
Theorem dispatch_key_limits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
exists bs kb,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) /\
w2n kb+32<=w2n heap_limit /\w2n(block_key_address bs)+52<=w2n heap_limit.
Proof.
intros D start Site.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(bs & kb & Lo & Al & Bs & Wk & Space).
exists bs,kb;split;[exact Bs|];split;[exact Wk|].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
destruct(initialized_tail_state_record input ctxt s0 k st D Visit)as(bs2 & top & BB & Hp & High).
rewrite B in BB;injection BB as <-.
unfold heap_ptr_at in Hp;rewrite Pt in Hp;injection Hp as <-.
lia.
Qed.
End Qz2e7f.
