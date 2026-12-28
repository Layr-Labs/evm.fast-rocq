From Candidate Require Import ProofBatch0009 ProofBatch0056 ProofBatch0000 ProofBatch0004 ProofBatch0065 ProofBatch0073 ProofBatch0054 ProofBatch0062 ProofBatch0042 ProofBatch0046 ProofBatch0014 ProofBatch0055 ProofBatch0043 ProofBatch0053 ProofBatch0013 ProofBatch0044 ProofBatch0076 ProofBatch0075 ProofBatch0069 ProofBatch0039 ProofBatch0035 ProofBatch0024 ProofBatch0070 ProofBatch0015 ProofBatch0049 ProofBatch0057 ProofBatch0102 ProofBatch0117 ProofBatch0078 ProofBatch0001 ProofBatch0080 ProofBatch0091 ProofBatch0063 ProofBatch0016 ProofBatch0118 ProofBatch0106 ProofBatch0047 ProofBatch0023 ProofBatch0036 ProofBatch0052 ProofBatch0061 ProofBatch0026 ProofBatch0005 ProofBatch0037 ProofBatch0095 ProofBatch0018 ProofBatch0022 ProofBatch0006 ProofBatch0030 ProofBatch0051 ProofBatch0059 ProofBatch0012 ProofBatch0045 ProofBatch0025 ProofBatch0019 ProofBatch0038 ProofBatch0034 ProofBatch0060 ProofBatch0027 ProofBatch0033 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0111 ProofBatch0087 ProofBatch0028 ProofBatch0066 ProofBatch0003 ProofBatch0081 ProofBatch0007 ProofBatch0077 ProofBatch0090 ProofBatch0083 ProofBatch0082 ProofBatch0072 ProofBatch0088 ProofBatch0084 ProofBatch0064 ProofBatch0089 ProofBatch0058 ProofBatch0011 ProofBatch0067 ProofBatch0041 ProofBatch0008 ProofBatch0020 ProofBatch0017 ProofBatch0021 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0074 ProofBatch0092 ProofBatch0071 ProofBatch0068 ProofBatch0086 ProofBatch0079 ProofBatch0085 ProofBatch0116 ProofBatch0101 ProofBatch0093 ProofBatch0112 ProofBatch0098 ProofBatch0094 ProofBatch0099 ProofBatch0096 ProofBatch0100 ProofBatch0105 ProofBatch0097 ProofBatch0002.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith pan_globals pan_to_crep pan_to_word loop_to_word.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation SourceDeclarations SourceOrder SourceFacts BaselineCompiler MachineConfigCorrect MachineInterference BackendConfigFacts BaselineArtifactLayout.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Stdlib Require Relations ZArith List Ascii Lia Setoid NArith Bool FMapPositive.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof pan_simpProof pan_structsProof pan_to_crepProof pan_to_targetProof loop_to_wordProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.compiler.backend Require wordLang backend_common labLang lab_filter lab_to_target stack_to_lab stackLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_word wordConvs word_to_stack backend.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendSimplify FrontendStructs FrontendGlobals Target Complete Sections ConcreteCertificate CompilerConfig StackNames Frontend WordPipeline Stack RawCalls StackAllocation StackRemoval FrontendWords.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof lab_filterProof backendProof stack_allocProof stack_namesProof stack_rawcallProof word_gcFunctions stack_to_labProof word_simpProof data_to_word_gcProof.
From Galette.cakeml.semantics.proofs Require semanticsProps evaluateProps.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.compiler.backend.semantics Require wordSem backendProps targetSem targetProps labSem labProps stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From InitE.Target Require Configuration ReducedTypes RegisterNameFacts ReducedEncoderCases.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require comp_semantics state_rel gc.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.

Module QaPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qh6 QT QZ Qaul QXe QbU Qgn QQ Qai QcB QJ Qbh QN QG QaJ Qdi QiX Qad QaS Qd4 Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem fresh_caller_links {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock s ->evaluate(QcB.fresh_tx_call,s)=(None,t) ->
(forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->heap_ptr_at s h ->
sourceBase<=w2n bs /\w2n bs+80<=w2n h /\linked_block_index s bs) ->
caller_table_links t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & Ts & G & Dom & Byte & Mem).
rewrite TG in Ts;injection Ts as <-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low & Above & h & r & Hr & (D & Cell) & R & W).
unfold heap_ptr_at in Hr;rewrite H in Hr;injection Hr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & Floor & Tx & Ptr & A & Cap & Rows).
rewrite TG in Tx;injection Tx as <-.
destruct(returning_fresh_transaction_fields_after_record start s t M B At Run)as(owner & Tx & Fl).
rewrite TG in Tx;injection Tx as <-.
split;[exact Fl|split].
- intros spec I.
destruct(ordered_linked_row t tx (heap_next tx(n2w 72)) stop stop tx_rows spec ltac:(lia)
(N.le_refl _) (tx_row_compatible _ I) I Rows)as(q & Sq & Tq & _).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+ unfold sourceBase in Low;unfold gas_cell in *;rewrite Mem;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ apply(widen_truncate_row t tx stop r ltac:(lia));apply(truncate_row_segments s t tx r R Dom Byte).
intros b len x Seg [L End];pose proof(proj1 R)as(Base & Width & Str & Contents).
destruct(reusable_table_contents_segments s tx _ _ _ _ Contents Base Str b len Seg)as(Lb & _ & Roof).
apply Mem;lia.
Qed.
End QaPi.

Module QapR.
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
Import extra.
Import Parameters.
Import QbN QJv Qas QlG QY QbX Qzr QnM Qap QaPi QaO Qgn QaL QQ Qai Ql9 QcB QJ QTJ QN QG Qad Qao QhZ Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import alignment.
Definition admission_index_path (start pre m e first:state 64 HostMemory.HostMemory)
lower bs pl rows n bo arr ws (cells:word 64->Prop):Prop:=
reached QG.entry_call start tx_body pre /\
evaluate(QcB.fresh_tx_call,pre)=(None,m) /\
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m /\lower<=clock e /\
mapped first /\prior_withdrawal_catalog first bo arr pl rows n bs ws /\receipt_catalog_seed start first bs pl rows n bo arr /\
encoded_descriptor_seed start first bo arr /\w2n sponge_frontier<=w2n pl /\
(exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\
transaction_request_invariant bo arr pl rows n bs cells pre /\
gas_cell m bo 24=gas_cell first bo 24 /\
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).

Theorem admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->caller_table_links m.
Proof.
intros M B U P (At & Fresh & Path & Time & _ & _ & _ & _ & Sponge & (c & C) & _ & (_ & Cats) & _) Link.
assert(Fsite:reached QG.entry_call start QcB.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by( pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(fresh_caller_links start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0 & _ & Pl & _) & _ & (hp & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
rewrite Bg0 in Bg;injection Bg as <-.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
split;[lia|exact(conj End Link)].
Qed.
End QapR.

Module QFc.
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
Import extra.
Import Parameters.
Import QaAe QMp QY QU Qzr Qhx QaL Ql9 Qco Qa5 QaQ QN QH9 Qs0 Qblw.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import alignment.
Local Example sender_after_environment:
spine_slot mark_msg (strlit "sender") environment_allocation=true /\
spine_slot process_message_binding (strlit "sender") msg_node=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma sender_local_at_invoke {F}(m e site:state 64 F):
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0 & Env & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(spine_slot_sound _ _ _ _ _ _ After(proj2 sender_after_environment))
(spine_slot_sound _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.

Definition sender_reservation {F}(site:state 64 F):=
exists bs tx msg fence first key,
FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
has_word site(strlit "m")msg /\has_word site(strlit "sender")key /\
gas_cell site msg 16=Word key /\reserved_address_key site bs tx msg fence first key.

Lemma reserve_sender_at_invoke {F}(site:state 64 F)bs tx msg fence first key owns:
message_tables_owning site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->
has_word site(strlit "m")msg ->has_word site(strlit "sender")key ->
gas_cell site msg 16=Word key ->sender_reservation site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(seed_owned_runtime_tables site bs tx msg fence first owns Tables) Region).
Qed.
End QFc.

Module Qa0M.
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
Import extra.
Import Parameters.
Import QBm Qb0 QlG QMp QaKd QY QU QaAf QbX QmF Qav Qzr QnM Qhx Qap QZ Qak QaO QCB QaL QQ QaeL QbST QMM Qka QGp Qcew Qai Ql9 Qaf QcB QJ QTJ Qa5 Qaa QN QaHn QauT QG Qad Qao QhZ QbSU QoK Qagf QaxR Qblw QaHb QIb QbI6 Qae.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import alignment.
Import Qdp QapR.
Definition sender_aligned_at {F}(sc:state 64 F):Prop:=
forall msg key,has_word sc(strlit "m")msg ->gas_cell sc msg 16=Word key ->aligned 3 key.

Import QFc.
Definition sender_at_invocation (start site:state 64 HostMemory.HostMemory)lower:=
sender_aligned_at site /\
exists e,reached QG.entry_call start environment_allocation e /\
reached environment_allocation e invoke_message site /\lower<=clock e /\
(caller_table_links e ->caller_table_links site) /\
sender_reservation site /\
exists pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells.

Theorem ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcB.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached QG.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(QcB.fresh_tx_call,pre)=(None,m) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
lower<=clock site ->
inv m ->ordinary_fresh_tables bo arr pl rows n bs cells m ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\
inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\
lower<=clock e /\warming_state_frame e site /\gas_cell site bo 24=gas_cell e bo 24 /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(environment_protects_interval e bs pl rows n bo arr protected /\environment_recipient_seed e /\environment_input_recipient e bs) ->
creation_count_source e lower ->forall c,cells c ->sender_at_invocation start site lower).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached QG.entry_call start QcB.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start pre m lower bs pl rows n bo arr c M (declaration_base _ _ _ D) U P
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fsite Fresh(Cats c C) SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply frame_slot_offset;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun (e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n sponge_frontier<=w2n x /\forall h,heap_ptr_at e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\forall protect,sender_protected_pair u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:has_word e(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
destruct(sender_at_creation start e a u bs pl rows n bo arr tx log buf key mv _ M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) ToA R Bound Send MemKeep Layout (or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia) Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(present_sender_pair u tx key _ Hit)]. }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\lower<=clock e /\
inv e /\warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold heap_ptr_at in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(warming_block_rows e site bs pl rows n bo arr c prop (proj2 Ie c C) _ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected (GapE & RecipientSeed & InBlock) Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached tx_body pre invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(path_code _ _ (proj1 M) _ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).

destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(out & p & q & tx0 & log0 & buf0 & dir0 & floor0 & key0 & _ & _ & _ & Tail & Align & _ & Sq & _).
assert(Se:has_word e(strlit "sender")key0)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold has_word in SenderE,Se;rewrite SenderE in Se;now injection Se as <-. }
assert(Reserve:sender_reservation site).
{ refine(reserve_sender_at_invoke site bs tx msg fence first_table key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold has_word;rewrite(sender_local_at_invoke m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed
(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(warmed_caller_links e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold has_word in Nm,Named.
rewrite Named in Nm;injection Nm as <-.
rewrite SenderCell in Cell;now injection Cell as <-. }
assert(InvE:forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\ lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H)) M (declaration_base _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia) Path Cells Sponge ltac:(lia) _ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(catalog_table_header_floor e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(warming_recipient_from_environment start e a sn s1 mv tab M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qa0M.

Module QdwT.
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
Import extra.
Import Parameters.
Import words.
Import asm.
Import alignment.

Import Qb0 Qb3 QlG QU QbX Qav Qzr QnM Qhx Qap QceA Qa0M Qak QaO Q8N QKv QaE3 QaL QQ QaeL Qn0 Qai Ql9 QcB QJ QTJ Qa5 QN QG Qaz Qad Qao QhZ Qagf Qblw QaHb QIb Qae.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Theorem guarded_sender_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcB.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcB.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem guarded_sender_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcB.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_sender_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QdwT.

Module Qash.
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
Import QN QT QJ QQ QG Qab Qa5 Qaa QcI Qni Qoo Qbs Qb3 Qa0 QaL Qag QdC Qce.
Import alignment.
Import SourceSemantics.
Import Quh Qkm Qc4 Qb0 QrY Qn0 Qka QmF QhZ Qms QlE QsV QM5 QiX QcB QEN QbX Qclz Qbz2 QaO Qai Qbu Qac Qaa Qaf Qad QaA Qbx Qau QcA.
Import SourceSemantics Parameters.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG QaO Qau Qbx QdX.
Import QFj QaY Qbg Qav Qak.
Import Qac.
Import Qbu.
Import QaL.
Import Parameters SourceSemantics.
Import QbH Quh Qbz2 QaYY QdC Qni Qoo Qb3 Qa0 QaO QfZ.
Import QaB Qat Qce QbP QaC QfS QeY Qdj QcD Qba QaI.
Import Qbs Qjd QbB.
Import QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import QeZ Qbl Qag Qbt Qt5 QeR QbC Qbo QbK.
Import Qqw Qf2 Qju QaP Qga.
Import Qcl.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import Q4J QK4 Qa4.
Import Qbgj QaMw QjU QbvZ QarC Qbv.
Import QavN.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda QU Qa9 QaG Qf3.
Import Qwh QbS Qwp QrU Qai QbJ Qsw QfH Qqf.
Import Qw9 QJ9 Qa5 Qay QZI QaL Qbu Qdv Qab Qdz QakP Qch.
Import QacN Qarc QyS Qaj2 QT1 Qbnh QapX QagC QdL Qae QpL Qb6 Qbm QtA.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Import words alignment.
Import QT QN QJ Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ QU QaG Qf3 Qbm.
Import Qwj QapX Qij QcK Qck Qcd.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import alist.
Import option.

Import QaA QT Q06 QaBr QaG QQ Qab QJ Qac Qey QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QcN QES Qaa Qah.
Import QfE QaN9.
Import Qja Qk7 Qbx Qdv Qay Qcd QbG QZ.
Import QLz QbC4 Qpz QlE.
Import QaYY Qbz2.
Import QMU QaB1.
Import Qc4 QcR QdN QNg Qaf Qce.
Import QQV.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

 
Lemma history_tail_effects_sf {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall a u v,history_tail_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->history_tail_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[exact(read_only_observation (fun x:state 64 F=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

 
Theorem joint_prefix_actual input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>guarded_transaction_state first bo arr pl rows n bs ws s /\block_environment_rows s bs bo /\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->
reached QG.entry_call start beacon_call_site b ->state_frame first=state_frame b ->J first ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached QG.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E(G & Gap & W);split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G)|split].
- change(block_environment_rows(state_frame v)bs bo);rewrite E;exact Gap.
- change(memory(state_frame v)x=memory first x);rewrite E;exact W. }
destruct(systems_before_loop start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(unique_beacon_call_state start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration block_tx_spine _ initial bret(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site)eq_refl NextB)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:state_frame h=state_frame(set_var(strlit "lasth")val bret)).
{ exact(read_only_observation(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
destruct(fresh_call_block_frame start u v lower M B Visit U P ltac:(lia) Run1)as(hf & H & _ & _ & Dom & Byte & Older).
destruct(older_receipt_rows u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq & Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+ exact(fresh_transaction_request_output start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+ intros c C;exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+ exact(proj2(older_block_rows u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+ rewrite(block_fresh_preserves_older start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+ apply(history_ancestor_output u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as <-;exact Before.
+ intros c Wc;exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+ exact(eq_trans(history_ancestor_preserves_block input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+ exact(ancestor_receipt_rows u v bo arr pl rows n bs ws Mu Run1 C Rows).
+ exact(ancestor_block_rows u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+ rewrite(history_ancestor_preserves_older input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)
ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as <-;exact XBs)Run1);exact W.
Qed.
End Qash.

Module QHt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qap Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QaA Qfr Qa0 Q00.
Import Qfw Qb0 QdX.
Import QdN Qac.
Import Qc4 QcR.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Example history_call_is_system:exists args,history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.

 
End QHt.

Module QcYX.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp.
Import Qq4 QqR Qsq Qb7 Qdi.
Import QbAG QXZ QiX QXU QfZ Qob QZ.
Import QbEs QbEr Qhy Qe4 Qfk QaEU Qcs Qfd Qbx Qau Qch.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qa5k.


Import Qtn Qe8 Qei.
Import QkB QaH Qjm QqC Qj3.

Import Qb5v.

 
Definition reusable_read_record_gap {F}(en:state 64 F) bo owner tab (gb:word 64)(gn:N):=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 (table_address r) /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\Qar.table_stride r=24 /\24<=gn /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) \/ (base=gb /\bytes=gn) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
table_outside_segment base bytes (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qar.table_stride r).

Theorem reusable_read_record_gap_base {F}(en:state 64 F) bo owner tab gb gn:
reusable_read_record_gap en bo owner tab gb gn ->reusable_read_record en bo owner tab.
Proof.
intros(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & _ & Outside).
exists bs,hp,r;repeat (split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.

Theorem reusable_read_preserves_gap_word {F}(en fin:state 64 F)bo owner tab gb gn val (a:word 64):
mapped en ->reusable_read_record_gap en bo owner tab gb gn ->contained_word gb gn a ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M (bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Wide24 & Outside) Cell Mark.
destruct(returning_block_mark en fin bs (table_address r) val (proj1 M) Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
destruct(Outside gb gn ltac:(intuition))as(Lo & Hi & Apart).
change(memory(state_frame fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:reusable_instance_ready u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame en u hp hp (table_address r) (table_bytes r) (Qar.table_stride r) 3 (table_arrays_at r) Content (N.le_refl _) Width Stride).
- exact(f_equal (@memaddrs 64 _) Entry).
- exact(f_equal (@be 64 _) Entry).
- intros b0 n0 cell Seg At;change(memory(state_frame u)cell=memory en cell);now rewrite Entry. }
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Entry).
rewrite(reusable_set_segment u z hp r key (n2w 1) rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(state_frame u)a=memory en a);now rewrite Entry.
Qed.
End QcYX.

Module QbEz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp.
Import Qq4 QqR Qsq Qb7 Qdi.
Import QbAG QXZ QiX QXU QfZ Qob QZ.
Import QbEs QbEr Qhy Qe4 Qfk QaEU Qcs Qfd Qbx Qau Qch.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qb5u QER.


Import Qb5w.

Import Qtn Qe8 Qei.
Import QkB QaH Qjm QqC Qj3.
Import Qb5v Qbh Qg7.
Import QcYX Qcd4.

 
Definition system_block_lookup_ownership_gap {F}(sys:state 64 F) lower bo (gb:word 64)(gn:N):=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->has_word st(strlit "addr")target ->code_row_at st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
heap_ptr_at sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn.

Lemma ownership_gap_base {F}(sys:state 64 F) lower bo gb gn:
system_block_lookup_ownership_gap sys lower bo gb gn ->system_block_lookup_ownership sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(reusable_read_record_gap_base _ _ _ _ _ _ (Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.

 
Definition entry_system_read_table_gap {F}(s:state 64 F) cap bo (gb:word 64)(gn:N):=exists bs r,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\
reusable_instance_ready s cap r /\Qar.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qar.table_stride r)) /\
88<=w2n gb /\24<=gn /\w2n gb+gn<=w2n bo /\
let ar:=table_arrays_at r in table_outside_segment gb gn (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qar.table_stride r).

Theorem entry_system_read_to_reusable_gap {F}(s en:state 64 F) bo owner tab (stop:word 64) gb gn:
entry_system_read_table_gap s owner bo gb gn ->block_prefix_frame s en owner ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->
allocated_through(w2n stop)(globals en) ->reusable_read_record_gap en bo owner tab gb gn.
Proof.
intros(bs & r & Bs & Slot & BL & BH & BoL & (Low & Width & Wide & Content) & Stride & Outside & GLo & GW & GHi & GOut)
(G & Dom & Byte & Cells) Old Gap Tab (hp & H & Bound & Cap).
pose proof(reusable_table_contents_segments s owner (table_address r) (table_bytes r) (Qar.table_stride r) (table_arrays_at r) Content Low Wide)as Bounds.
assert(R:reusable_instance_ready en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s en owner hp (table_address r) (table_bytes r) (Qar.table_stride r) 3 (table_arrays_at r) Content ltac:(lia) Width Stride Dom Byte).
intros b n a Seg [L Hi];destruct(Bounds b n Seg)as(Lb & _ & End);apply Cells;lia. }
assert(Loaded:leaf_table_slot en bs 72 (table_address r)).
{ destruct Slot as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cells;[exact Val|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first [exact Outside|exact GOut|split;[lia|]].
all:unfold table_outside_segment;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold array_segments,table_segment;auto 8.
Qed.

Lemma entry_table_system_ownership_gap {F}(sys:state 64 F) lower bo gb gn:
(forall owner,heap_ptr_at sys owner ->entry_system_read_table_gap sys owner bo gb gn) ->
system_block_lookup_ownership_gap sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(entry_system_read_to_reusable_gap sys en bo owner tab stop gb gn (Entry owner H));try assumption.
- change(block_prefix_frame sys(state_frame en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Frame.
Qed.
End QbEz.

Module Qaca.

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

Import QG Qai Qah QJ Qaf QT QN Qak Qav QQ Qaa Qac.

Import QeB.

Import Qao QQ Qab.

Import Qau.

Import QaO.

Import QU.

Import QQ QG Qaf QJ Qac QN QT Qaa.

Import Qah.

Import Qai Qjy Qao Qac.



Import QT Qai Qjy Qaf QJ Qac QN QG.

Import QeB QhA QQ Qak Qab.


Import Base.
Import SourceSemantics.

Import QT QU Qap Qak QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qao.

Import Parameters.
Import extra.

Import Qac.

Import Qjy QeB QhA.

Import Qaa Qah Qav.



Import Qjg.

Import Qah QJ Qaf Qaa QG Qac QN QT Qai QeB.

Import Qac.


Import QG Qaf QJ Qaa QN QT QQ.


Import QG QJ Qaf QN QT Qaa Qah.



Import list.

Import Qah QG QJ Qaf QN QT Qaa.



Import Qj2.


Import QhA.


Import QG QT QN QQ QJ Qaf Qaa Qac QaA Qau Qao QU.


Import Qab.







Import Qai.

Import QhA QkP QeB Qak Qav QaO.


Import QkP QhA QG Qai Qak Qav QQ QT QN.

Import QT QN QU QJ Qac.

Import QQ Qah Qaa.



Import Qao Qab Qaf.










Import Qai QG Qaf Qav Qak.


Import QeB QkP Qdg.





Import QaO.




Import Qzo Qj2 Q8a.

Import QhA Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import QCi QzC Qjy QeB QAA QkP Qly Qn5 Qoc QG Qpc Qoq QgO Qb0 Qdg Qav Qak QQ QT QN QJ.


Import Qjg Qaa.


Import QhA QG QQ QT QN QJ Qav Qak QU Qaa Qac Qai Qaf Qah.


Import Qj2.

Import Relations.

Import Qai QaO QU Qaa Qab.
Import Qzo.

Import QeB.
Import panSem.

Import Qac.

Import lemmas.

Import QT QN QU QQ.
Import asm.









Import alignment.




Import QJ Qau.

Import Qac.


Import Qaa Qaf Qab.


Import Qah.

Import Qab.

Import Qah.






Import Qai.

Import QT QN.

Import QU QQ.


Import Qau QJ.

Import Qao.


Import Qaf Qab Qaa Qak QG QJ.



Import Qah.





Import Qac.










Import QkP.



Import QkP.
Import finite_map alist.
Import QN QT QJ Qaf QU.






Import QG.




Import Qao.


Import QQ.





Import Qaa.

Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qpc QG QT QQ QJ.

Import Qb3 QN.





Import Qao.


Import QJ.






Import QeB.



Import QN QT QJ Qaf QU Qau.

Import Qaa QaO.

Import QN QU.

Import QQ.
Import QT.


Import QJ.

Import Qau.

Import alist.
Import panProps.
















Import Qap QG Qak Qav.


Import QaO.

Import Qaa Qah.

Import QaO.

Import Qaf.

Import Qai.


Import QT QN QU Qau.







Import QQ.


Import QN QT QJ Qaf.



Import QG Qc4 Qb0.




Import QT QU Qau QN QQ.





Import Qac.



Import QJ Qaa.


Import Qai.



Import QkP.






























Import QJ Qaf QN QT QQ Qah QgO Qaa.


Import Qab QN QT Qac Qaa QG QQ QJ.

Import Qab Qaa Qaf.

Import QU QN QT QJ Qaf Qab QQ Qah Qac.


Import Qah QJ.

Import Qaa.

Import QT QN QU QJ Qac.


Import Qah Qao QaA.

Import Qaa.

Import Qah.



Import Qab.







Import QQ QN QT QJ QU.
Import Qab Qaa.

Import QQ QN QT QJ QU Qab Qaa Qac Qah Qau.




Import QT QN QU.

Import QJ Qac.

Import QQ Qah Qaa.


Import Qao Qab Qaf.








Import QaA.

Import QG.



Import Qap.

Import Qak QaO Qbb.


Import Qai.


Import Qau.





Import Qav.


Import Qaz.

Import Qcb.




Import QcA.






Import Qb3 Qb0.

Import Qc4 QcR QdN.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qbb.












Import ZArith.











Import Classical.


Import QN QQ QJ QU.


Import Qap.

Import Qau.


Import QN.

Import Qau Qac.


Import Qab.

Import Qac.




Import Qah.

Import Qbb Qah QQ QaA.
























Import QQ.



Import Qaf.



Import Qah.


Import QT QN QU Qau Qao QQ Qah.







Import Qao QaA Qah.



Import QU QJ QQ QT QN Qaa Qab Qah.













Import Qah.


Import Qdg Qak Qav Qai.








Import QG QJ Qaf Qab QQ QN QT QU Qac Qak Qah Qaa.

Import Qai.



Import Qau Qac QJ QN QG QT Qaf.



Import QT QN Qaa QJ.



Import Qaf.

Import QQ.




Import QaO Qai.

Import Qap QJ.

Import Qah Qac QJ Qaf QG QQ QN QT Qaa Qao QU Qab.











Import QQ QN QT QJ QU Qab Qaa.

Import Qau.

Import Qac.

Import Qak Qdg QkP QG.

Import Qav.


Import Qdg.

Import QG Qai QJ Qaf Qaa Qak Qav Qac QQ Qab QN QT QaO QU Qah.


Import QkP.


Import QQ.





Import QQ.

Import QT QN QU QQ.

Import Qac.




Import QN QT QU Qac.

Import QJ QQ.




Import QJ QQ.



Import QQ.

Import Qac.


Import Qau Qaf QG.
Import Qak Qao.

Import Qah.

Import QeB.

















Import Qao.






Import Qav.


Import QT QN QU Qac.







Import QQ.

Import QJ.


Import Qau.


Import QU Qau QN QT QQ.


Import QQ Qac.

Import Qab.
Import SourceAllocation.























Import QQ Qau.

Import Qab Qaa.

Import Qac.




Import QaA.















Import Qao QU QJ QT QN QQ Qac Qaa.


Import QnG.


Import Qau.






Import Qah.


Import Qac.



Import Qac.





Import QkP.




Import QaO.



Import QT QQ QN QJ QU.





Import Qau.




Import QaO.


Import QN QT QJ Qah Qaa QQ Qab.

Import QQ.

Import QkP.








Import QQ.

Import QkP.








Import QaA.



Import QkP Qai QG Qaa Qak QQ.


Import QaO.






Import QkP.







Import Qaz.








Import Qac.




Import Qac.



Import Qah.




















Import QaA.



Import QT QQ.

Import QN QJ.










Import QN QT QJ QG QQ Qac QU.



Import QaA.

Import Qah.



Import Qao Qaf Qab.





Import Qaz.















Import Qah Qav Qap Qak QaO QQ Qai Qaf QJ QN QG.


Import QT Qah Qbb Qaf QJ QN QG.



Import Qaz.


Import Qai.

Import QN QT QJ Qaf Qah QU.

Import Qbb QG Qau Qao QQ.

Import Qaa QcA QG.

Import Qab Qak QG.



Import Qav QU Qap.

Import Qab Qao.

Import Qap.



Import Qap.


Import QaO.

Import QaA.

Import Qau.

Import Qah.

Import Qb3.

Import Qb0.



Import Qc4 QcR QdN Qac.

Import Qaz.

Import Qcb.






Import Ast HostMemory.

Import QaA QT QU Qav Qap Qak QQ Qab Qac QJ Qaa QN QG Qao.









Import QT QU QQ Qac QN.


Import QaA QT QU QQ Qab QJ Qac QN.
















Import Qcb.




Import Qaz.








Import QN QT.





Import QN QT QU QQ.

Import QJ Qaf Qai QG.


Import Qaa.

Import Qac.















Import QaA Qah.




Import Qab.

Import Qbb Qap Qab.















Import QN QT QQ QU Qao.

Import QaA.

Import Qah.


Import Qaf QG Qav QJ QQ Qac.

Import QJ Qac QU.

Import QN QT.


Import QT QQ QN.


Import QN QJ Qaf.

Import Qah.

Import QaO.


Import Qaa.

Import Qap.

Import Qao.








Import Qab Qaa.


Import Qah.






Import Qav Qak.
















Import QN QT QU QQ.



Import QJ Qaf Qab.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg Qpc.

Import Qoq QgO Qb0.






Import Qak Qav QQ.








Import QT QN QJ QU QQ.







Import Qaz.












Import QN QT QU.

Import Qau QQ.




Import QT QU QQ Qab Qac QJ QN.










Import QU QN QT.

Import QQ QJ.

Import QQ Qah.





Import QT QU QN QQ.

Import Qau QN QT.









Import Qac.


























Import Qak Qav Qah.





Import QQ QG QN QT Qak Qav QJ.

Import Qab Qaa Qac Qao QU Qah Qaf.







Import Qab.



Import Qaa Qai Qav Qdg.




Import QhA.


Import QkP QeB.




Import Qai QN QT.

Import QJ Qaf Qah.

Import QU Qbb.

Import QG Qau QQ Qao Qaa.

Import QcA.

Import Qab Qak.

Import Qav Qap.



Import QaO.

Import QaA.

Import Qb3 Qb0.


Import Qc4 QcR QdN Qac Qaz Qcb.









































Import Qaf Qaa.






Import Qav.

Import QkP.











Import Qac.




Import Qak QG.

Import Qap Qai.









Import QaA.





Import Qaz.







Import Qah.






Import QN.

Import QJ.

Import QJ QN.



Import Qaa.







Import QN QT QQ.


Import Qai Qav.

Import QN QJ Qaf.


Import QN QT QJ.

Import Qac.


Import QU.


Import Qab.







Import QJ.


Import QQ.



Import QN QT QJ Qaf.

Import QU.


Import QN QQ QJ QG Qaa Qaf.

Import QT QU.

Import Qau Qao.



Import QJ.







Import Qac.


Import QN QQ.













Import Qav Qak.


Import Qac QN QT QJ Qaf QG Qao.


Import QaO Qaf QJ QN QG.

Import QsF QaLf QaKF QQI.


Import QN QT QJ QU.

Import QG QQ.

Import Qab Qak.

Import Qap.












Import Qdg.



Import Qah QaO Qaf.





Import QG Qak QQ Qab QT QN Qau Qac Qdg QJ Qav QaA.

Import Qjg QhA.



Import Qaz.

Import QN QT QJ Qaf Qah QU.

Import Qbb QG Qau Qao QQ.

Import Qaa QcA.

Import Qab Qak.

Import Qav Qap.






Import Qb3.















Import QbX.












Import Qcb.




Import Qab.











































































Import QeB.





































Import QG QQ.

Import QN QT QJ QG.

Import QU.

Import Qak QQ Qab Qdg.


Import QN QJ QG.


Import Qaf.


















Import Qaa.


Import QN QT QJ Qaf Qah QU.

Import QG QQ.

Import Qaa.

Import Qab Qak.


Import Qav Qap.
Import QaO.

Import Qb0.
Import Qc4 QcR Qac.

Import Qcb.


























Import QcR QaO.










Import QN QT QJ Qaf Qah QU.

Import Qbb QG QQ.
Import Qab.

Import Qap.
Import Qc4 QcR QdN.


Import QbX.




Import QN QT QJ Qaf QG Qao.

Import Qaf QU.



Import QaO.

Import QG.


Import QaO.


Import QsF.

Import Qah Qai QJ Qaf QG QQ QN QT Qab Qak QU.

Import Qav.

Import Qaa QaO.




Import QaO.



Import Qaa Qjg.

Import Qav.





Import QAW.

Import Qac Qaa QU Qah QJ Qaf Qab QQ QG QN QT Qao.




Import QU Qah QJ Qaf Qab QQ QG QN QT Qao.

Import Qak Qav Qaa QaO Qai.

Import QhA QJ Qav.





Import Qaa.

Import Qak Qav.







Import Qai.


Import QaO QaA Qaa.





Import Qah QN QQ QG Qaa QJ QU.



Import QQ QU Qac QJ QN QT Qau.


Import QQ.


Import Qac.





Import Qau.

Import QN QT Qah.




Import Qav Qaa Qac QJ Qaf QG QQ QN QT Qab QU Qak Qai Qah.



Import Qap Qaz Qao.



Import Qab QQ QG Qaf QJ Qaa.

Import QN QT Qao.



Import QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qah.




Import Qah Qac.




Import QaA.








Import QQ.


Import Qah.

Import Qab.

Import QG QJ Qaf QQ Qab QT QN Qau QcA.

Import Qaa QU Qao Qah.


Import Qah.


Import Qah.






Import QU QaA QQ QJ QN QT.

Import QN QT QQ Qac QJ QaA QU.







Import QlG QT Qah QU QbX Qap QaO QQ Qab QJ Qaa QN Qao QhZ Qau.

Import Qau Qac.








Import Qah QQ QG QN QT QJ Qaf QU Qab Qaa.




Import QJ Qaa Qac QQ QG QN QT QU.











Import pan_commonProps.

Import Qaz QbX Qap.



Import QU Qaa QQ QN QT Qaf QJ.










Import QU.





Import QG Qah Qao QJ.












Import Qaa Qab Qao Qah.



Import QTc.

Import Qah.







Import QJ.

Import Qab.

Import Qah QG QU Qac QQ Qak Qaf.

Import QN QT Qao QaA Qaa QJ.


Import QQ Qau.

Import QaA.






Import QJ Qac.






Import Qaa Qah.










Import Qah.












Import Qap.











Import QG Qaa Qaf QJ QU QQ QN QT Qab Qav Qak.

Import Qau.


Import Qac.

Import Qah.



Import Qap.


Import QG QJ Qaf QN QT Qau QU Qab Qao.

Import QQ QG.

Import Qaa.







Import QN QT QJ Qaf Qaa Qab QQ QG Qao QU.

Import QQ.


Import QG Qap Qak.





Import QU QaA QQ QJ QN QT.

Import Qac QN QJ Qaf.


Import QaO Qab Qaa QJ.

Import QN QT QJ QQ.

Import QN QT Qah Qbb QQ Qaf QJ Qaa QG.

Import Qav Qak Qaz Qcb QQ.

Import QU.

Import QaA.


Import QU QJ Qaf.

Import Qao.

Import QT QQ Qab QN Qac.


Import Qaa QG.






Import QT QU QJ QQ QG Qaf Qab.


Import QN QT QJ Qaf QQ Qao Qab Qaa Qac Qah QU Qak.




Import QG QaA.








Import QJ QQ QU Qab Qak QN QT.

Import Qac Qah QaO Qao.



Import QeB QJ Qaf QN Qah.

Import QN QU.

Import QT.





Import QaO QG Qaa.

Import HostMemory.

Import Qaf.


Import QT QN QU.

Import QaA QQ.

Import Qau.




Import QN.

Import Qao.


Import Qap.


Import Qau.


Import Qau.
Import Qao.


Import Qab Qaa.



















Import Qap Qak Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.




Import QT.
























Import QT QN QJ Qaf Qbb QG Qaa QQ QU.

Import Qah Qao.

Import Qau.

Import Qap.

Import QT QN QJ Qaf QG QQ Qaa QU.


Import Qap.

Import Qah.












Import Qao.

Import Qai.

Import Qak Qav.

Import Qah Qaa Qab.


Import QT QN QJ Qaf QG QQ Qaa QU.


Import QJ.



Import QN QJ Qaf Qaa QaO.







Import Qaf Qah.




Import Qao Qbb Qab.

Import Qah.

Import QaO Qai Qah QQ QG QJ Qaf QN QT Qab Qaa Qak Qav Qap.




Import Qah Qav Qak QQ Qai Qaf QJ Qaa QN QG Qao.







Import Qab QQ QJ Qaf Qaa QU QN QT Qao.


Import QN QU QJ QT.



Import Qac Qaa QJ QQ QG Qaf Qab QU QN QT Qao Qah.






Import QJ Qaa Qah Qao.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qao.



Import QJ Qaa.














Import Qau QJ.



Import Qac.


Import QG QT QN QJ Qaf Qaa QQ QU Qau.


Import Qac QU Qab.
Import Parameters.




Import QJ.



Import Qab Qac.








Import QG Qac Qab.

Import Qah.






Import QU QQ QJ Qac QN.


Import QQ Qaf QT QN QU.

Import QJ QG Qaa Qac Qau.

Import QcA Qao QaA.







Import QcA.





Import Qah Qao QaA.




Import list rich_list.

Import QJ QN QT QU.







Import Qap.

Import QT.

Import Qaa Qao.


Import QU.

Import QT QN QJ Qap QG Qaa QQ.

Import Qav.

Import Qai.


Import QaA QT QU QQ Qab Qac Qaf QJ Qaa Qao Qau.
Import QN.








Import FunctionalExtensionality PropExtensionality.


Import Qav.


Import QG QT QN QJ Qaf Qab QQ Qak Qav Qai QU.





Import Qc4 Qb0.
Import QdN QcR Qac.

Import Qcb Qaz.



Import QN QT Qaa.

Import QN QT QU QaA QQ.


Import Qau QaA QJ QU.

Import Qao QG QJ Qaf Qau QcA Qab.


Import Qaz Qcb.






Import Qcb Qbb Qah QG Qaf QJ QQ QT QN Qaa Qaz Qav Qak.

Import Qaz.

Import QT Qah Qbb QQ Qaf QJ Qaa QN QG QcA Qao Qau.





Import QTc.

Import QTc.


Import QU Qac.


Import QTc.




Import QavC QSy.


Import Qap Qak Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.

Import Qav QT.

Import QaO.

Import Qao.

Import QlG.

Import QhZ QnM.



Import QgO QaA.



Import QTJ QbX.

Import Qah Qbb QhZ.

Import Qcb.

Import QcR Qb0.









Import Qcb.


Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qaf Qai QaO Qao QcR Qb3 QbX.

Import Qac.

Import QhZ QaA.

Import QbX Qao QG QN QT QJ Qaf QQ Qab Qaa Qai QaA.







Import QbX Qap QG QJ Qaa QaO Qai QU QN QT QQ Qak Qaf Qab.









Import QhZ QbX.

Import QT QN QJ Qb3 Qab QQ Qai Qao Qaa QG.

Import QaO Qah.



Import Qao.


Import QN QT QU QQ Qab QG QJ Qao Qau.

Import Qb3.

Import Qaa Qac QaO.

Import Qai QhZ QbX.

Import Q8N Qn0.



Import Qn0 Qb3 QKv Qau.





Import Qn0 QKv Qb3 QbX.

Import Qah Qbb.



Import Qao QbX QaA Qau QcA Qai.





Import Qn0 QKv Qb3.

Import QFj QTJ.



Import QaE3.

Import QMU.




Import QbX QG Qc4 Qb0 QcR Qcb Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz.

Import Qkm.



Import Qah Qoo Qb3 QG QQ QN QT QJ QaO Qai Qab Qaa.

Import Qc4 QcR QdN Qaf.

Import QaA.

Import Qb0.

Import Qkm Qoo.

Import Q8N.

Import Qc4 Q8N.
Import Qawl QbEw QFj.


Import Qkm QaO QsV.


Import QbX QTJ.


Import Qc4 QdN Qac.

Import QcR QaO Qai.


Import QbX.
Import QTJ QnM QFy Qru QsV.





Import QDv.


Import QFy Qru QsV.


Import Qcb Qaz.


Import QaE3.

Import QDv.

Import QMU QFy Qn0.

Import Qn0 QDv QMU QnM QJ Qaf QG QU QN QT QQ Qab Qaa Qak Qav QlG Qaz Qao Qai Qap Qb3 Qcb.

Import QaO QKv.

Import List.

Import Qn0 QbX QJ Qaf QG QQ Qab Qaa Qai Qao Qb3 Qac QhZ.

Import QFy Qc4 Qb0 Qaz QsV QN QT.

Import Qoo QsV Qkm QcA QG QaO Qau.

Import Qaz QU Qac QN QT QJ Qaf QQ QG.

Import QaA.

Import QT QU QJ QQ Qak Qab.

Import Qaz.


Import QMU.



Import QG QJ Qaa QU Qao QlG Qap QaO Qai QQ QN QT Qav Qak Qab.


Import QaO QKv Qb3.

Import Qaf.



Import QbAP Qcb.

Import QFj Qav Qak.


Import Qah QaO.



Import Qbb Qah Qaa Qcb.

Import QMU QDv.

Import QaA Q9a Qah Qav QGq QDv Qap Qak QaO Qbb QQ Qab Qai QJ Qoo Qaa QG Qao.

Import QFj.

Import Qb3.

Import QZL.

Import QN QT QJ QQ QG Qab Qaa Qoo Qb3.

Import Qkm Qc4 Qb0 Qn0 QhZ QsV QbX QaO Qai Qac Qaa Qaf QaA Qau QcA.




Import Qab Qao.









Import Qab.


Import QT QN QJ Qaf Qap QG Qaa QQ QU.

Import Qah.


Import Qao.

Import Qab.


Import Qbb Qah Qaf.

Import QaA QT QQ Qab Qaf QJ Qac QN Qao.


Import Qbb Qaa Qah.





Import QMU.

Import Qdg Qao.

Import Qb3 Qab QU.


Import Qau.

Import Qoo Qah.


Import Qb3.

Import QaA.

Import Qb3 QaO.


Import Qdg.


Import QN QT Qaf QJ QG Qbb.



Import Qai QQ Qab QaO QU.

Import Qah.

Import Qaa QaA.

Import Qau.

Import Qoo.

Import QN QT QJ Qaf QG QQ Qao Qau Qdg.

Import QaA Qb3 Qaa QU Qak Qav Qap QT QN.

Import QaA.


Import QT QN QaA QQ.


Import QJ Qah Qao Qau.

Import QG Qao.

Import Qaf.

Import Qbb Qaa QJ Qaf QG QT QN QU.


Import Qap Qak.

Import Qcb Qah Qbb.

Import Qai2 QZL Q9a QGq.

Import Qash.

Import Qc4 QcR QdN Qdg Qai.












Import Qau.












Import Qao QsV QcA Qac.

Import QcR Qc4 Qb0 QU QaA Qac Qai Qak Qab Qaa QG QQ QN QT Qaf QJ.

Import QbX Qav.

Import Qau.






Import QMU.

Import QJ.

Import Qau.

Import Qn0.


Import QHt.
Import QcR Qau.
Import Qc4 QaO Qb0.
Import QPE.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Lemma open_system_call2 {F}(u v:state 64 F)args:
panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z /\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
system_call_entry args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.

 



 



 
End Qaca.

Module QbNt.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp.
Import Qq4 QqR Qsq Qb7 Qdi.
Import QbAG QXZ QiX QXU QfZ Qob QZ.
Import QbEs QbEr Qhy Qe4 Qfk QaEU Qcs Qfd Qbx Qau Qch.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import QER.





Import QkB QaH Qjm QqC.
Import Qbh Qg7.
Import QcYX Qcd4.

Import QbEz Qb5w.
Import QbEs Qfk Qe4 Qb5u.
Import Qcc.
Import Qa5k.
Import Qtn Qe8 Qei Qj3 Qb5v.

 
Theorem matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals result) ->
code_row_at result owner tab stop ->system_code_continuation sys result fin target ret ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w /\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap (hp & H & Bound & Cap) Row
(lookup & codefin & cv & At & Code & Key & Done & Keep) XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) At));exact Name).
pose proof(reached_return_time _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(system_lookup_workspaces _ start sys lookup lower bo (proj2(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
destruct(Keep hp H Cap)as(next & New & Sizes & Ts & Dom & _ & Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:code_row_at lookup owner tab stop).
{ apply(code_row_frame_cells result lookup owner tab stop Row Ts Dom);unfold gas_cell.
- apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv a (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as W.
pose proof(XBuf _ _ _ At (proj1(Live _ _ (reached_root _ _))))as XB.
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv x (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as WX.
destruct Done as(ready & finish & Visit & Eq & Tail & Frame & Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(state_frame ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(state_frame ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.

Theorem block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
code_row_at st owner tab stop ->has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn) ->
contained_word gb gn x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Ms.
destruct(block_lookup_frame_reached_read _ st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- change(memory(state_frame last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(reusable_read_preserves_gap_word en fin bo owner tab gb gn val x Me (Own en MarkAt Entry Key) XGap Mark)as W.
assert(Ce:allocated_through(w2n stop)(globals en))by(change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Entry).
pose proof(mark_heap_credit (w2n stop) _ (proj2 mark_heap_checks) en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:allocated_through(w2n stop)(globals before))by(change(allocated_through(w2n stop)(globals(state_frame before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
pose proof(Qaa.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) Here));exact Name).
destruct(system_lookup_workspaces after_block_read start sys before lower bo (proj1(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
pose proof(XNib _ _ _ Here (proj1(proj2(Live _ _ (reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D (Qaa.reached_trans _ _ _ _ _ _ Sys Here) H Cap ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) U P Read ltac:(lia))as Witness.
change(memory(state_frame last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(witness_word_kept before done_ x rv (path_code _ _ (proj1 Ms) _ _ ReadAt) Witness Read).
change(memory(state_frame before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(state_frame en)x=memory st x);now rewrite Entry.
Qed.

Theorem system_code_from_block_read_x input ctxt s0 k sys fin lower bo off ret gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->system_block_lookup_ownership_gap sys lower bo gb gn ->
contained_word gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w /\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(ownership_gap_base sys lower bo gb gn OwnG)as Own.
destruct(system_two_marks_with_code_row input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)
as(st & last & rv & target & At & Read & Cut & Addr & Fresh & (owner & tab & stop & Row & Old & Gap & Credit & Base & Prefix) & result & Exit & Carry).
destruct(matched_block_lookup_code_row input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time) Name Small Old Gap Credit Row Addr Read
(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast & Word).
pose proof(block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time) Name Old Gap Credit Row Addr Read
(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix) XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(returning_marked_heap_floor block_lookup_tail st last (w2n stop) rv (path_code _ _ (path_code _ _ (proj1 M) _ _ Sys) _ _ At) eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:code_row_at result owner tab stop)by(change(code_row_at(state_frame result)owner tab stop);now rewrite Exit).
assert(Cr:allocated_through(w2n stop)(globals result))by(change(allocated_through(w2n stop)(globals(state_frame result)));now rewrite Exit).
destruct(matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)
as(ready & finish & Visit & Tail & Frame & Clock & End & EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(state_frame result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(state_frame result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End QbNt.

Module QbNu.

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

Import QG Qai Qah QJ Qaf QT QN Qak Qav QQ QaR QaK Qaa Qac.

Import QeB.

Import Qao QQ Qab.


Import QaO.

Import QU.

Import QaK QQ QG Qaf QJ Qac QN QT Qaa.

Import Qah.

Import Qai Qjy Qao Qac.



Import QT Qai Qjy Qaf QJ Qac QN QG.

Import QeB QhA QQ Qak Qab.


Import Base.
Import SourceSemantics.

Import QT QU Qap Qak QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qbv Qao.

Import QaK.
Import Parameters.
Import extra.

Import Qac.

Import Qjy QeB QhA.

Import Qaa Qah QaK Qav.



Import Qjg.

Import Qah QJ Qaf Qaa QG Qac QN QT Qai QeB.

Import Qac.


Import QG Qaf QJ Qaa QaK QN QT QQ.


Import QG QJ Qaf QN QT Qaa Qah.



Import list.

Import Qah QG QJ Qaf QN QT Qaa.



Import Qj2.


Import QhA.


Import QG QT QN QQ QaK QaR QJ Qaf Qaa Qac QaA Qao QU.


Import Qab.

Import QaH.






Import Qai.

Import QhA QkP QeB Qak Qav QaO.


Import QkP QhA QG Qai Qak Qav QQ QT QN.

Import QT QN QU QaK QaR QJ Qac.

Import QQ Qah Qad Qaa.



Import Qao Qab Qaf.










Import Qai QG Qaf Qav Qak.


Import QeB QkP Qdg.





Import QaO.




Import Qzo Qj2 Q8a.

Import QhA Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import QCi QzC Qjy QeB QAA QkP Qly Qn5 Qoc QG Qpc Qoq QgO Qb0 Qdg Qav Qak QQ QT QN QJ.


Import Qjg Qaa.


Import QhA QG QQ QT QN QJ Qav Qak QU Qaa Qac Qai QaR Qaf Qah.

Import QaK QaR.

Import Qj2.

Import Relations.

Import Qai QaO QU QaK Qaa Qab QaR.
Import Qzo.

Import QeB.
Import panSem.

Import Qac.

Import lemmas.

Import QT QN QU QQ.
Import asm.









Import alignment.




Import QJ.

Import Qac.

Import QaK.

Import Qaa Qaf Qab.


Import Qah.

Import Qab.

Import Qah.






Import Qai.

Import QT QN.

Import QU QQ.


Import QJ.

Import Qao.


Import Qaf Qab Qaa Qak QG QJ.


Import Qad.

Import Qah Qar.





Import Qac.










Import QkP.



Import QkP.
Import finite_map alist.
Import QN QT QJ Qaf QU.






Import QG.




Import Qao.


Import QQ.





Import Qaa.

Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qpc QG QT QQ QJ.

Import Qb3 QN.





Import Qao.


Import QJ.






Import QeB.



Import QN QT QJ Qaf QU.

Import Qaa QaO.

Import QN QU.

Import QQ.
Import QT.


Import QJ.


Import alist.
Import panProps.
















Import Qap QG Qak Qav.


Import QaO.

Import Qaa Qah.

Import QaO.

Import Qaf.

Import Qai.


Import QT QN QU.







Import QQ.


Import QN QT QJ Qaf.



Import QG Qc4 Qb0.


Import QaR.


Import QT QU QN QQ.





Import Qac.



Import QJ Qaa.


Import Qai.



Import QkP.









Import Qad.





















Import QaK QJ Qaf QN QT QQ Qah QgO Qaa.


Import Qab QN QT Qac Qaa QG QQ QJ.

Import Qab Qaa Qaf.

Import QaK QU QN QT QJ Qaf Qab QQ Qah Qad Qac.


Import Qah QJ.

Import Qaa.

Import QT QN QU QaK QaR QJ Qac.


Import Qah Qao QaA.

Import Qaa.

Import Qah.


Import Qad.

Import Qab.







Import QaK QQ Qad QN QT QJ QU.
Import Qab Qaa.

Import QaK QQ Qad QN QT QJ QU Qab Qaa Qac Qah.




Import QT QN QU.

Import QaK QaR QJ Qac.

Import QQ Qah Qad Qaa.


Import Qao Qab Qaf.








Import QaA.

Import QG.



Import Qap.

Import Qak QaO Qbb.

Import Qcc.

Import Qai.

Import QaH.






Import Qav.


Import Qbd Qaz.

Import Qcb Qbv.


Import Qbe Qam.

Import Qa3 Qar.







Import Qb3 Qb0.

Import Qb4 Qc4 QcR QdN Qe3.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qbb.

Import QhX.











Import ZArith.










Import Qad.

Import Classical.


Import QN QQ QJ QU QaH.

Import Qa3.

Import Qbv Qap.


Import Qa3 Qbv.

Import QN Qbv.

Import Qar Qam Qac.


Import Qab.

Import Qac.

Import Qar Qbd QaH.



Import Qah QaH.

Import Qbb Qah QQ QaA.

Import Qbe.

Import Qam.








Import Qbe.














Import QQ.

Import Qad.


Import Qaf.



Import Qah.


Import QT QN QU QaK Qao QQ Qah.







Import Qao QaA Qah.



Import QU QaK QJ QQ QT QN Qaa Qab Qah.













Import Qah.


Import Qdg Qak Qav Qai.





Import Qad.



Import QG QJ Qaf Qab QQ QN QT QU Qac QaK Qak Qah Qaa QaR.

Import QaK.
Import Qai.



Import Qac QJ QN QG QT Qaf.



Import QT QN Qaa QJ.



Import Qaf.

Import QQ.




Import QaO Qai.

Import Qap QJ.

Import Qah Qac QJ Qaf QG QQ QN QT Qaa Qao QU Qab.



Import QaK.








Import QaK QQ Qad QN QT QJ QU Qab Qaa.

Import Qar.

Import Qac.

Import QaR Qak Qdg QkP QG.

Import Qad Qav.


Import Qdg.

Import QG Qai QJ Qaf Qaa Qak Qav Qac QQ Qab QN QT QaR QaO QU QaK Qah.


Import QkP.


Import QQ.





Import QQ.

Import QT QN QU QQ.

Import Qac.




Import QN QT QU Qac.

Import QJ QQ.




Import QJ QQ.



Import QQ.

Import Qac.


Import QaR Qaf QG.
Import Qak Qao.

Import Qah.

Import QeB.






Import Qad.











Import Qao.






Import Qav.


Import QT QN QU Qac.







Import QQ.

Import QJ.




Import Qad QU Qam QN QT QQ.


Import QQ Qac.

Import Qab.
Import SourceAllocation.




Import Qam.









Import Qam Qad.

Import QaK.




Import Qa3 QaH.





Import QQ.

Import Qab Qaa.

Import Qac.




Import QaA.





Import QaK.










Import Qao QU QJ QT QN QQ Qac Qaa.


Import QnG.








Import Qah.


Import Qac.



Import Qac.



Import Qad.


Import QkP.




Import QaO.



Import QT QQ QN QaK QJ QU.









Import QaO.


Import QN QT QJ Qah QaK Qaa QQ Qab.

Import QQ.

Import QkP QaK.



Import Qad.





Import QQ Qam Qad.

Import QkP.

Import Qam.







Import QaA.



Import QkP Qai QG Qaa Qak QQ.


Import QaO.






Import QkP.







Import Qaz.








Import Qac.




Import Qac.



Import Qah.




















Import QaA.



Import QT QQ.

Import QN QJ.










Import QN QT QJ QG QQ Qad Qac QU Qam.



Import QaA.

Import Qah.


Import Qam.

Import Qao Qaf Qab.





Import Qaz.

Import Qbd.


Import QaH.

Import Qar Qbe.






Import Qa3.




Import Qa3 Qbd QaH Qam Qar Qad Qbe.

Import Qah Qav Qap Qak QaO QQ Qcc Qai Qaf QJ QaH QN QG Qad.
Import Qam.

Import QT Qah Qbb Qcc Qaf QJ QhX QN QG.


Import Qa3.

Import Qbd Qaz.


Import Qai.

Import QN QT QJ Qaf Qah QU Qbv.

Import Qbb QG Qao QQ.

Import Qaa QG Qad.

Import Qab Qak Qa3 QG.



Import Qav QU Qap.

Import Qab Qao.

Import Qap.



Import Qap.


Import QaO.

Import QaA.


Import Qah.

Import Qb3.

Import Qb0.



Import Qb4 Qc4 QcR QdN Qac.

Import Qaz.

Import Qar Qcb Qe3.


Import Qbe.



Import Qam QaH.

Import Ast HostMemory.

Import QaA QT QU Qav Qap Qak QQ Qab Qac QJ Qaa QaH QN QG Qad Qao.


Import Qar Qam QaK.

Import Qa3 Qbe QaH.





Import Qa3.

Import Qa3 QT QU QQ Qac QaH QN Qam Qar Qad Qbe.


Import QaA QT QU QQ Qab QJ Qac QaH QN.


Import Qam.

Import Qbd.

Import Qbe.


Import Qbe.



Import QaH.




Import Qcc.



Import Qcb.




Import QaH Qaz.








Import QN QT Qa3 QaH Qar Qam Qad.





Import QN QT QU QQ Qad.

Import QJ Qaf Qai QG.


Import Qaa Qad.

Import Qac.








Import Qam.







Import QaA Qah.


Import Qa3.


Import Qab.

Import Qbb Qap Qab.




Import QhX Qcc.






Import Qam.

Import QaH.




Import QN QT Qad QQ QU Qao.

Import QaA.

Import Qah.


Import Qaf QG Qav QJ QQ Qac.

Import QJ Qac QU.

Import QN QT.

Import QaR.

Import QT QQ QN.


Import QN QJ Qaf.

Import Qah.

Import QaO.


Import Qaa Qad.

Import Qap.

Import Qao.








Import Qab Qaa.


Import Qah.






Import Qav Qak.
















Import QN QT QU QQ QaK.



Import QJ Qaf Qab.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg Qpc.

Import Qoq QgO Qb0.






Import Qak Qav QQ.








Import QT QN QJ QU QaK QQ.






Import Qam.

Import Qam Qbe QaH Qaz.


Import Qam.







Import Qad.



Import QN QT QU.

Import QQ.

Import Qad QaH Qar.


Import Qam.

Import QT QU Qb4 QQ Qab Qbd Qac QJ QaH QN Qam Qad.

Import Qa3 Qbe.


Import Qam QaH.


Import Qad.




Import Qad.

Import QU QN QT.

Import QQ QJ.

Import QQ Qah.




Import Qad.

Import QT QU QN QQ.

Import Qad QN QT.









Import Qac.




Import Qam.






Import Qar QaH.







Import Qam.









Import Qak Qav Qah.





Import QQ QG QN QT Qak Qav QJ Qad.

Import Qab Qaa Qac Qao QU Qah QaK Qaf Qar.


Import Qam.





Import Qab.



Import Qaa Qai Qav Qdg.




Import QhA.


Import QkP QeB.



Import Qbd Qb4 Qe3.

Import Qai QN QT.

Import QJ Qaf Qah.

Import QU Qbv Qbb.

Import QG QQ Qao Qaa.

Import Qad.

Import Qab Qak Qa3.

Import Qav Qap.



Import QaO.

Import QaA.

Import Qb3 Qb0.

Import Qb4.

Import Qc4 QcR QdN Qac Qaz Qar Qcb.

Import Qe3 Qam.

Import Qbd Qbe.

Import Qcc.



Import QaH.
































Import QaR.



Import Qaf Qaa.






Import Qav.

Import QkP.



Import QaK.








Import Qa3 Qac QaH Qam Qar Qad Qbe.




Import Qak QG.

Import Qap Qai.








Import Qar Qam QaK.

Import QaA.





Import Qaz.







Import QaH Qah.






Import QN.

Import QJ.

Import QJ QN.



Import Qaa.







Import QN QT QQ.


Import Qai Qav.

Import QN QJ Qaf.


Import QN QT QJ.

Import Qac.


Import QU.


Import Qab.

Import QaH.

Import Qam QaH.



Import QaK.


Import QJ.


Import QQ.



Import QN QT QJ Qaf.

Import QU.


Import QN QQ QJ QG Qaa Qad Qaf.

Import QT QU.

Import Qao.



Import QJ.







Import Qac.


Import QN QQ.

Import Qbd.


Import QaH Qad.

Import Qam.




Import QaK.




Import Qav Qak.


Import Qac QN QT QJ Qaf QaR QG Qao.


Import QaO QaR Qaf QJ QN QG.

Import QsF QaLf QaKF QQI.

Import QaR.
Import QN QT QJ QU.

Import QG QQ.

Import Qab Qak.

Import Qap.












Import Qdg.



Import Qah QaO Qaf.

Import Qad.


Import QaK.


Import QG Qak QQ Qab QaR QT QN Qac Qdg QJ Qav QaA.

Import Qjg QhA.



Import QaR.
Import Qaz.

Import QN QT QJ Qaf Qah QU Qbv.

Import Qbb QG Qao QQ.

Import Qaa Qad.

Import Qab Qak Qa3.

Import Qav Qap.






Import Qb3.


Import Qam.










Import QaK.



Import QbX.












Import Qcb.




Import Qab QaK.








Import Qbd.


Import Qbd.


Import Qar Qad.



Import QaH.



Import QaK.


Import Qbd.

Import Qbd Qam.



Import Qcc.

















Import Qar Qbe.






Import QaR.



Import QaK.

























Import QeB.





































Import QG QQ.

Import QN QT QJ QaR QG.

Import QU.

Import Qak QQ Qab Qdg.


Import QN QJ QaR QG.


Import Qaf.


















Import Qaa.


Import QN QT QJ Qaf Qah QU.

Import QG QQ.

Import Qaa Qad.

Import Qab Qak Qa3.


Import Qav Qap.
Import QaO.

Import Qb0.
Import Qc4 QcR Qac.

Import Qar Qcb.


Import Qbd.
























Import QcR QaO.





Import Qbd.



Import Qbd.


Import QN QT QJ Qaf Qah QU.

Import Qbb QG QQ.
Import Qab.

Import Qap.
Import Qc4 QcR QdN.


Import QbX.




Import QN QT QJ Qaf QaR QG Qao.

Import Qaf QU.



Import QaO.

Import QG.


Import QaO.


Import QsF.

Import QaR Qah Qai QJ Qaf QG QQ QN QT Qab Qad Qak QU.

Import Qav.

Import Qaa QaO.



Import Qar QaH.

Import QaO QaK.



Import Qaa Qjg.

Import Qav.


Import QaH.



Import QAW.

Import QaK Qac Qaa QU Qah QJ Qaf Qab QQ QG QN QT Qao.

Import Qad Qfe Qam.

Import QaK.


Import QU Qah QJ Qaf Qab QQ QG QN QT Qao.

Import QaK Qak Qav Qaa QaO Qai.

Import QaR QhA QJ Qav.





Import Qaa.

Import Qbv Qak Qav.


Import QaK.





Import Qai.


Import QaO QaA Qaa.

Import Qad QaK.




Import Qah QN QQ QG Qaa QJ QU.



Import QaH QQ Qar Qad QU Qac QJ QN QT QaK.


Import QQ.


Import Qac.






Import QN QT Qah.




Import Qav QaH Qfe Qam Qad QaK Qaa Qac QJ Qaf QG QQ QN QT Qab QaR QU Qak Qai Qah.



Import Qap Qaz QaK Qao.



Import Qab QQ QG Qaf QJ Qaa.

Import QN QT Qao.



Import Qar Qam Qad Qbd Qbe Qa3 QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qah.


Import QaH.

Import Qfe.

Import Qah Qac.




Import QaA.








Import QQ.


Import Qah.

Import Qab.

Import QG QJ Qaf QQ Qab QT QN.

Import Qaa QU Qao Qah.

Import QaK.

Import Qah.


Import Qah.

Import Qar Qam.

Import Qad.




Import Qar Qam QU QaA Qad QQ QJ QN QT.

Import QN QT Qad QQ Qac QJ Qar Qam QaA QU.



Import QaH.

Import Qam Qar Qad.

Import Qbe.


Import QlG QT Qah QU QbX Qap QaO QQ Qab QJ Qaa QN Qam Qar Qad Qao QhZ.

Import QaH Qar Qac Qam.



Import QaH.





Import Qar Qam Qah QQ QG QN QT QJ Qaf QU Qad Qab Qaa.

Import QaH.



Import Qar QaH Qam Qad QJ Qaa Qac QQ QG QN QT QU.











Import pan_commonProps.

Import Qaz QbX Qb4 Qap.

Import Qar Qbd Qk1 Qam Qad.

Import QaH.

Import Qbe QU Qaa QQ QN QT Qaf QJ.

Import Qa3 Qbe.









Import QaH Qbe Qad Qam Qar QU.

Import Qbd.

Import Qa3.



Import QG Qah Qao QJ Qar.


Import Qa3.


Import Qar.

Import QaH.





Import QaH.


Import Qaa Qab Qao Qah.



Import QTc.

Import Qah.



Import Qfe Qam Qad.




Import QJ.

Import Qab.

Import Qah QG QU Qac QQ Qak Qaf.

Import QN QT Qao QaA Qad Qaa QJ.


Import QQ Qad.

Import QaA.






Import QJ Qac.






Import Qaa Qah.

Import Qam.









Import Qah.








Import Qa3 Qam Qar QaH Qad Qbe.




Import Qap.








Import Qar.

Import Qar.


Import Qad QG Qaa Qaf QJ QU QQ QN QT Qab Qav Qak.


Import Qar Qam.

Import Qac.

Import Qah.



Import Qap.


Import QG QJ Qaf QN QT QU Qab Qao.

Import QQ QG.

Import Qaa.







Import QN QT QJ Qaf Qaa Qab QQ QG Qao Qad QU.

Import QQ.


Import QG Qap Qak.





Import Qar Qam QU QaA Qad QQ QJ QN QT.

Import QaH Qac QN QJ Qaf.

Import Qbe.

Import QaO Qab Qaa QJ.

Import QN QT QJ QQ.

Import QN QT Qah Qbb QQ Qaf QJ Qaa QG Qbv Qad.

Import Qav Qak Qaz Qcb QQ Qam Qar.

Import QU.

Import QaA.


Import QU QJ Qaf.

Import Qao.

Import QT QQ Qab QN Qac Qam.


Import Qaa QG Qad.


Import QaH Qam Qar Qbd.



Import Qar Qam Qad.

Import QT QU QJ QQ QG Qaf Qab.


Import QN QT QJ Qaf QQ Qao Qab Qaa Qac Qad Qah QU Qak.




Import QG QaA Qam.








Import QJ QQ Qfe Qam Qad QU Qab Qak QN QT.

Import Qac Qah QaO Qao.



Import QeB QJ Qaf QN Qah.

Import QN QU.

Import QT.





Import QaO QG Qaa Qad.

Import HostMemory.

Import Qad Qaf.


Import QT QN QU.

Import QaA QQ.





Import QN.

Import Qao.


Import Qap.




Import Qao.


Import Qab Qaa.

Import QaH.








Import Qam Qar.

Import Qfe.

Import Qbe.




Import QaH Qar.




Import Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbe Qbd Qa3 Qar Qam Qaz Qac QU Qab.




Import QT.
























Import QT QN QJ Qaf Qbb Qcc Qad QG Qaa QQ QU.

Import QhX Qah Qao.


Import Qap.

Import QT QN QJ Qaf QG QQ Qaa Qad QU.


Import Qap.

Import Qah.






Import Qcc QhX.

Import Qcc.

Import Qcc.




Import Qao.

Import Qai.

Import QaR Qak Qad Qav.

Import Qah Qaa Qab.


Import QT QN QJ Qaf QG QQ Qaa Qad QU.


Import QJ.



Import QN QJ Qaf Qaa QaO.







Import Qaf Qah.

Import Qa3.



Import Qao Qbv QaR Qbb Qcc Qab.

Import Qah.

Import Qcc QaO Qai Qah QQ QG QJ Qaf QN QT Qab Qaa Qak Qav Qad Qap.

Import Qcc.



Import Qah Qav Qak QQ Qcc Qai Qaf QJ Qaa QN Qad QG Qao.







Import Qab QQ Qa3 QJ Qaf Qaa QU QN QT Qad Qam Qao.


Import QN QU QJ QT.



Import Qac Qaa QJ QQ QG Qaf Qab Qad QU QN QT Qao Qah.






Import QJ Qaa Qah Qao.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qao.



Import Qad QJ Qaa.














Import Qad QJ.

Import Qar.


Import Qac.


Import QG QT QN QJ Qaf Qaa QQ QU.


Import Qac QU Qab Qad.
Import Parameters.




Import QJ.



Import Qab Qac.







Import QaH.

Import Qbe QG Qac Qab.

Import Qah.






Import QU QQ QJ Qac QN Qad.


Import QQ Qaf QT QN QU.

Import QJ QG Qaa Qac.

Import Qao QaA.




Import Qad.








Import Qah Qao QaA.




Import list rich_list.

Import QJ QN QT QU.







Import Qap.

Import QT.

Import Qaa Qao.


Import QU.

Import QT QN QJ Qap QG Qaa QQ.

Import Qav.

Import Qai.


Import QaA QT QU QQ Qab Qac Qaf QJ Qaa Qad Qao.
Import QN.








Import FunctionalExtensionality PropExtensionality.


Import Qav.


Import QG QT QN QJ Qaf Qab QQ Qak Qav Qai QU QaR.





Import Qc4 Qb0.
Import QdN QcR Qac.

Import Qcb Qaz.

Import Qe3.


Import QN QT Qaa.

Import QN QT QU QaA QQ.

Import Qad.

Import QaA QJ QU.

Import Qao QG QJ Qaf Qab.


Import Qaz Qcb.



Import Qb4 Qe3 Qbd.



Import Qcb Qbb Qah QG Qaf QJ QQ QT QN Qaa Qaz Qbv Qav Qak QaH.

Import Qa3 Qaz.

Import QT Qah Qbb QQ Qaf QJ Qaa QN QG Qbv Qad Qao.

Import QaH.




Import QTc.

Import QTc.


Import Qbe Qar Qad QU Qac.


Import QTc.




Import QavC QSy.


Import Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbe Qbd Qa3 Qar Qam Qaz Qac QU Qab.

Import Qav QT.

Import QaO.

Import Qao.

Import QlG.

Import QhZ QnM.



Import QgO QaA.



Import QTJ QbX.

Import Qah Qbb QhZ.

Import Qcb.

Import QcR Qb0 Qka.









Import Qcb.


Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qaf Qai QaO Qao QcR Qb3 QbX Qad.

Import Qac.

Import QhZ QaA.

Import QbX Qao QG QN QT QJ Qaf QQ Qab Qaa Qai Qad QaA.







Import QbX Qap Qad QG QJ Qaa QaO Qai QU QN QT QQ Qak Qaf Qab.








Import QhZ QbX Qb4.

Import QT QN QJ Qb3 Qab QQ Qai Qao Qaa QG.

Import QaO Qah.



Import Qao.


Import Qad QN QT QU QQ Qab QG QJ Qao.

Import Qb3.

Import Qaa Qac QaO.

Import Qai Qka QhZ QbX.

Import Q8N Qn0.



Import Qn0 Qb3 QKv.




Import Qka.

Import Qn0 Qka QKv Qb3 QbX.

Import Qah Qbb.



Import Qao QbX QaA Qai.





Import Qn0 QKv Qb3.

Import QFj QTJ.



Import QaE3.

Import QMU.




Import QbX Qb4 QG Qc4 Qb0 QcR Qcb Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz.

Import Qkm.



Import Qah Qoo Qb3 QG QQ QN QT QJ QaO Qai Qab Qaa.

Import Qc4 QcR QdN Qaf.

Import QaA.

Import Qb0.

Import Qkm Qoo.

Import Q8N.

Import Qc4 Q8N.
Import Qawl QbEw QFj.


Import Qkm QaO QsV.


Import QbX QTJ.


Import Qka Qar Qa3.
Import Qc4 QdN Qac.

Import QcR QaO Qai.


Import QbX Qb4.
Import QTJ QnM QFy Qru QsV.





Import QDv.


Import QFy Qru QsV.


Import Qcb Qaz.


Import QaE3.

Import QDv.

Import QMU QFy Qn0.

Import Qn0 QDv QMU QnM QJ Qaf QG QU QN QT QQ Qab Qaa Qak Qav QlG Qaz Qam Qad Qao Qai Qap QaK Qb3 Qcb.

Import QaO QKv.

Import Qar.
Import List.

Import Qn0 QbX Qam Qar Qad QJ Qaf QG QQ Qab Qaa Qai Qao Qb3 Qac QhZ.

Import QFy Qc4 Qb0 Qka Qaz QsV QN QT.

Import Qoo QsV Qkm QG QaO.

Import Qar Qbe Qbd Qa3 Qaz QU Qac QN QT QJ Qaf QQ QG Qad Qam.

Import QaA.

Import Qbd Qbe Qar QaH Qa3 Qad Qam Qe3 Qb4 QT QU QJ QQ Qak Qab.

Import Qbd Qar Qaz QaH Qam.

Import QaH.

Import QMU Qka.



Import QG QJ Qaa QU Qao QlG Qap QaO Qai QQ QN QT Qav Qak Qab Qad.


Import QaO QKv Qb3.

Import Qaf.



Import QbAP Qcb.

Import QFj Qav Qak.


Import Qah QaO.



Import Qbb Qah Qaa Qcb.

Import QMU QDv.

Import QaA Q9a Qah Qav QGq QDv Qap Qak QaO Qbb QQ Qab Qai QJ Qoo Qaa QG Qbv Qad Qao.

Import QFj.

Import Qb3.

Import QZL.

Import QN QT QJ QQ QG Qab Qaa Qoo Qb3.

Import Qkm Qc4 Qb0 Qn0 Qka QhZ QsV QbX QaO Qai Qac Qaa Qaf Qad QaA.




Import Qab Qao.







Import Qbv.


Import Qab.


Import QT QN QJ Qaf Qap Qad QG Qaa QQ QU.

Import Qah.


Import Qao.

Import Qab.


Import Qbb Qbv Qah Qaf.

Import QaA QT QQ Qab Qaf QJ Qac QN Qad Qao.


Import Qbb Qaa Qah.





Import QMU.

Import Qdg Qao.

Import Qad Qb3 Qab QU.



Import Qoo Qah.


Import Qb3.

Import QaA.

Import Qb3 QaO.


Import Qdg.


Import QN QT Qaf QJ QG Qbb.



Import Qai QQ Qab QaO QU Qad.

Import Qah.

Import Qaa QaA.


Import Qoo.

Import QN QT QJ Qaf QG QQ Qao Qdg.

Import QaA Qb3 Qaa QU Qak Qav Qap QT QN.

Import QaA.


Import QT QN Qad QaA QQ.


Import QJ Qah Qao.

Import QhX QG Qao.

Import Qcc Qaf.

Import Qbb Qaa QJ Qaf QG QT QN QU.


Import Qap Qad Qak.

Import Qcb Qah Qbv Qcc QhX Qbb.

Import Qai2 QZL Q9a QGq.

Import Qash.

Import Qbd Qb4 QaH Qc4 QcR QdN Qdg Qai Qam.















Import QaH.


Import QaH.

Import QaH.






Import Qao QsV Qac.

Import QcR Qc4 Qb0 QaR QU QaA Qac Qai Qak Qab Qaa QG QQ QN QT Qaf QJ.

Import QbX Qav.

Import Qfe.




Import QaK.


Import QMU Qka Qar.

Import QJ.


Import Qn0.

Import Qc4 QcR.
Import QHt.

Import QcR.
Import Qc4 QaO Qb0.
Import QPE.


Import QbEz.

Import Qcc.


Import Qk1.

Import Qbd.

Import Qam.
Import Qaca QbNt QbEz.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Lemma guard_entry_read_table_gap(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):
guarded_transaction_state first bo arr pl rows n bs ws s ->block_environment_rows s bs bo ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
forall owner,heap_ptr_at s owner ->entry_system_read_table_gap s owner bo(block_key_address bs)(w2n bo-w2n(block_key_address bs)).
Proof.
intros(Ms & [O C] & Ptr & RowsR) Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG & _) & _ & Ix & _).
destruct Ix as(h & log & buf & items & r & Hh & _ & _ & _ & _ & _ & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre & r0 & post & -> & Slot & Width & Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(seed_runtime_group _ _ _ _ Gr)r0 In0)as(Ready & Sep).
assert(OwnBs:buffer_block_regions bs pl rows n log bo arr buf bs 80)by(unfold buffer_block_regions,withdrawal_block_regions;tauto).
assert(OwnBo:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ OwnBs)as(Lo & _ & Hi);destruct(Bounds _ _ OwnBo)as(BLo & _ & _).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(apart_as_segments _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(apart_as_segments _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.

 
Lemma located_floors(before sys:state 64 HostMemory.HostMemory)(x:word 64):
panSem.code before=guest_table ->reached exec_call before body sys ->environment_located before x ->
w2n sponge_frontier<=w2n x /\
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) /\
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp & _ & Nib & Sk & _).
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(reached_keeps_key _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key nibble_key after_mpt_calls exec_call=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key after_init_name exec_call=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.

 





 



 
End QbNu.

Module QbSY.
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
Import lemmas.
Import alignment.
Import extra.
Import asm.
Import SourceSemantics Parameters.
Import Qai QZ QN QT QJ Qaf Qah QU QG QQ Qak QY Qb0 Qac Qaz QfZ Qhp Qn0 QsV QaR Qfe QaK QMU Qok Qagp QcCT.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QKq.
Theorem joined_body_adapter input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
 
w2n(block_key_address bs)+52<=w2n x ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
joined_incorporation sys fin rv bs pl rows n bo arr ws ->
 
pm_callbacks start sys lower(bo+n2w 24)%w ->pm_callbacks start sys lower x ->
(exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w /\memory ready x=memory sys x) ->
guarded_transaction_state first bo arr pl rows n bs ws fin /\block_environment_rows fin bs bo /\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready & last & R & Tail & Frame & Clock & Prefix & PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof G as(Ms & [O C] & Ptr & Rows).
destruct(joined_system_return input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))
as(Cz & Count & RowsF0 & IKeep).
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev) 24 ltac:(lia)))as L24.
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1 & buf1 & bs1 & tab1 & _ & _ & _ & BA & _);exact BA).
pose proof(path_code _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")outside_block_callers body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name
ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in *;lia);lia)L24)as K24.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(state_frame fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(state_frame fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(system_rows_from_base_frame sys fin bs bo arr KeyBo BoTop (fun _=>RowsF0) Gap Rows)as(GapF & RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(mapped_preserved _ _ _ _ Run Ms)|split;[split|split]].
- exact(catalog_request_output_value fin bo arr pl rows n bs ws _ Cz(eq_trans Count(request_output_count_value sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold gas_cell;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End QbSY.

Module Q7z.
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
Import QT Qah QU QbX Qap QaO QQ Qab QJ Qaa QN Qam Qao QhZ.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qak Qav QQ QaR QaK Qaa Qac QeB Qao Qab QaO QU Qjy QhA Qap Qaz Qbv Qjg Qj2 QaA QkP Qdg Qzo Q8a QCi QzC QAA Qly Qn5 Qoc Qpc Qoq QgO Qb0 Qb3 Qc4 Qbb Qcb Qam QcR QdN QnG QsF QaLf QaKF QQI QbX QAW Qfe QTc QavC QSy QhZ QnM QTJ Q8N Qn0 QKv QFj QaE3 QMU Qkm Qoo QNg Qawl QbEw QsV QFy Qru QDv QbAP QZL Qai2 Q9a QGq Qash QHt QPE QbEz Qaca QbNt QbNu Qagp.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QKq QbSY.
Definition body_writers62(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:=
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) /\
joined_incorporation sys fin rv bs pl rows n bo arr ws /\
pm_callbacks start sys lower(bo+n2w 24)%w /\
pm_callbacks start sys lower x.
Definition call_writers5(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=
forall ls rv z,let sys:=set_locals ls(dec_clock u) in
system_call_entry args u sys ->reached QG.entry_call start body sys ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
body_writers62 start lower bo arr pl rows n bs ws x sys z rv.

 
Theorem system_call_step5 input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->
call_writers5 start lower bo arr pl rows n bs ws x first u args ->
forall before:state 64 HostMemory.HostMemory,panSem.code before=guest_table ->
reached exec_call before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->environment_located before x ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n(block_key_address bs)+52<=w2n x ->
guarded_transaction_state first bo arr pl rows n bs ws u /\block_environment_rows u bs bo /\memory u x=memory first x ->
guarded_transaction_state first bo arr pl rows n bs ws v /\block_environment_rows v bs bo /\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G & Gap & Wx).
destruct(open_system_call2 u v args Code Run)as(ls & rv & z & Body & -> & Rs & Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:state_frame(set_locals ls(dec_clock u))=state_frame u)by reflexivity.
pose proof(guarded_transaction_frame first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:block_environment_rows(set_locals ls(dec_clock u))bs bo)by(change(block_environment_rows(state_frame(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(state_frame(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(reached_trans _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep & Inc & CB24 & CBx).
destruct(located_floors before _ x CodeB(reached_trans _ _ _ _ _ _ RuB Rs)Loc)as(XSp & XNib & XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_ & [O _] & _);destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
pose proof(entry_table_system_ownership_gap _ lower bo _ _(guard_entry_read_table_gap first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x)by(unfold contained_word;lia).
pose proof(system_code_from_block_read_x input ctxt s0 k _ z lower bo 24 rv _ _ x D(reached_trans _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)
Own XGap ltac:(lia) XBo XSp XNib XBuf)as Dec.
destruct(joined_body_adapter input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl
(reached_trans _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz & Gapz & Wz).
assert(E2:state_frame(set_locals(locals u)z)=state_frame z)by reflexivity.
split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(block_environment_rows(state_frame(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(state_frame(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.

 
Definition timed_package_for62(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b b beacon_args /\
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).



Theorem package_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc & JB & Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End Q7z.

Module Qm7.
Import Qarl.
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
Import QT Qah QU QbX Qap QaO QQ Qab QJ Qaa QN Qam Qao QhZ.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qak Qav QQ QaR QaK Qaa Qac QeB Qao Qab QaO QU Qjy QhA Qap Qaz Qbv Qjg Qj2 QaA QkP Qdg Qzo Q8a QCi QzC QAA Qly Qn5 Qoc Qpc Qoq QgO Qb0 Qb3 Qc4 Qbb Qcb Qam QcR QdN QnG QsF QaLf QaKF QQI QbX QAW Qfe QTc QavC QSy QhZ QnM QTJ Q8N Qn0 QKv QFj QaE3 QMU Qkm Qoo QNg Qawl QbEw QsV QFy Qru QDv QbAP QZL Qai2 Q9a QGq Qash QHt QPE QbEz Qaca QbNt QbNu Qagp.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QKq QbSY.
Import Q7z QasB.
Definition timed_package_residuals64(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).

Import QasY Qasg.
Theorem package_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros D start U P Res.
refine(package_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qm7.

Module QauY.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaA QasY QasB Qasg Qarl Qc4 Qai2 Qb0 Q9a Qb3 QT Qah QcR Qav QZL QGq QDv QFy QnM Qru Qap QFj Qa0M QdwT Qak QaO QsV QdN Qbb Qcb Q8N Qash QQ QHt Qn0 Qab Qai Qaf QJ Qoo QTJ Qa5 Qaa QN QG Qaz Qbv QbAP Q7z Qm7 QMU Qao QNg QhZ Qkm.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition invocation_sender_alignment(start:state 64 HostMemory.HostMemory)lower:=
forall sc,reached QG.entry_call start invoke_message sc ->lower<=clock sc ->sender_at_invocation start sc lower.
Theorem sender_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(guarded_sender_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem sender_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros D start U P Res.
refine(sender_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QauY.

Module Qa8w.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QY QT Qee QvO QZ QbM Qaq QaN5 QaK Qef QafW QgM QQ Qex Qct QJ QaY Qac Qag Qow QN Qs2.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Parameters.

Theorem linked_start_exit {F}(s t:state 64 F) ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
let Live:=fun u=>linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b in
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->
state_frame en=state_frame s ->evaluate(prologue,en)=(r,z) ->prologue_exit r ->clock t<=clock z ->Live z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(reached_frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Visit & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Pre:exists u,Live u /\memory_globals before=memory_globals u /\memaddrs t=memaddrs u /\be t=be u).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)];
rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal (@memaddrs _ _) Entry)|symmetry;exact(f_equal (@be _ _) Entry)].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(linked_frame_transfer z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst
(Pro en z _ Visit Entry Body eq_refl Time))as((V & R & B & P) & L).
exists u;split.
+ exact(conj(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)
(exception_linked_memory st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+ split;[exact(f_equal (@memory_globals F) Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du & _ & Bu & _).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal (@memaddrs _ _) Hst).
assert(Bs:be st=be z)by exact(f_equal (@be _ _) Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal (@memaddrs _ _) Entry)|symmetry;exact(f_equal (@be _ _) Entry)]. }
destruct Pre as(u & (Stack & L) & Data & Dom & Byte).
pose proof(startup_stack_data u before ev rec Data Stack)as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->gas_cell last ev i=gas_cell before ev i).
{ intros i Small;unfold gas_cell;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(startup_stack_data last t ev rec End).
split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(linked_driver_heap_words u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+ intros;now rewrite Gt,Gl,Gu.
+ intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros i I;unfold gas_cell;rewrite Mt,<-Mu;apply W;lia.
Qed.
End Qa8w.

Module QaQZ.
Import QY.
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
Import QG Qmn Qvu Qai Qah Qcm Qcn QdF QJ Qaf QT QN Qak QbS Qav QQ Qaq QeV QaR QaK Qaa Qac QbF Qbf.

Import Qag QU Qab QeO QgT QyM Qfi QcZ Qa5 QeW Qa0 Qas Qsf Qaj QVi Qau Qmi QgM Qef Qct Qa8w Qex Qow QcA.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qar Qan Qa4 QaXF QUg QHT.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b).

Definition linked_prologue_writer f:=forall site args x body ls rt r y,
calls_here site f args ->reached prologue p site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
Live x ->Live y.

Theorem linked_prologue_writers z outcome:
mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->prologue_exit outcome ->lower<=clock z ->
linked_prologue_writer(strlit "move_ether") ->
linked_prologue_writer(strlit "emit_transfer_log") ->
linked_prologue_writer(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w /\memory_globals u=memory_globals w /\memaddrs w=memaddrs p /\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte (w & L & E & D & B).
exact(linked_frame_same_data w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E (eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B)) L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Get z D B).
apply(prologue_writer_inv p z Inv lower outcome(proj1 M) Run Exit Time).
- intros u t E (w & L & A & Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy & _ & By & _).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(mutates_names f Wr)as[->|[->| ->]].
+ exact(Move site args x body ls rt r y Here At En Call Good Low L).
+ exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+ exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
End QaQZ.

Module QaLr.
Import QY.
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
Import QG Qmn Qvu Qai Qah Qcm Qcn QdF QJ Qaf QT QN Qak QbS Qav QQ Qaq QeV QaR QaK Qaa Qac QbF Qbf.

Import Qag QU Qab QeO QgT QyM Qfi QcZ Qa5 QeW Qa0 Qas Qsf Qaj QVi Qau Qmi QgM Qef Qct Qa8w Qex Qow QcA.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End QaLr.

Module QaOr.
Import QY.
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
Import QG Qmn Qvu Qai Qah Qcm Qcn QdF QJ Qaf QT QN Qak QbS Qav QQ Qaq QeV QaR QaK Qaa Qac QbF Qbf.

Import Qag QU Qab QeO QgT QyM Qfi QcZ Qa5 QeW Qa0 Qas QaQZ QaLr Qsf Qaj QVi Qau Qmi QgM Qef Qct Qa8w Qex Qow QcA.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End QaOr.

Module Qb5O.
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
Import QYQ QaEr Qahh QfE QY QT Qah QHp Qbb Qq1 QQ QJ Qag Qqk Qqy QN Qha Qlm Qad QaS.
Import Qab Qak Qas QaL5 QaL6 Qc1 Qaq Qa4 Qai Qex Qac Qan Qaa QG Qbg QaK.
Import Q8L QaAN QaxM Qor QaW Qxu Qt6 Qbk QZ.
Import Qef QgM Qct Qbh QMQ QbDS QbM QdP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem linked_start_emitter input ctxt s0 k (x y:S) child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
linked_frame_state x child rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
linked_frame_state y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh ((Ev & Cur & (w & Empty) & base & sp & cap & fp & top0 & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest) &
R & (oldhp & Access) & Link) Run.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(emitter_band_word input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia) _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Capacity).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Capacity)) _)).
change(w2n hp<=scratchStart)in Lim.
specialize(Off 88 ltac:(lia)).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia. }
assert(Fields:forall i,i<=232 ->gas_cell y child i=gas_cell x child i).
{ intros i H;unfold gas_cell;apply Keep;rewrite Off by lia;lia. }
split.
- unfold active_child in Ev;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all: lazymatch goal with |- FLOOKUP _ ?key=_ =>
rewrite(full_globals_sound _ _ (preserves_key_sound key 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run);assumption end.
- destruct(dispatch_output_child_rows x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte
(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A & L).
split;[|split;[exists hp;exact A|exact L]].
refine(runtime_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
Qed.
End Qb5O.

Module Qb5P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbW QT QU QagS QdT QQ Qat Q7S QN QaU Qau Qh0.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import Qbc3 Qa4l QaDS QJ.
Import ListNotations.


Import QcO Qah Qb5.
Definition move_helpers:=List.map strlit ["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"u256_lt";"acct_copy";"u256_sub";"jset";"set_account";"u256_is_zero";"acct_is_empty";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"u256_add"].
Definition move_calls:=Eval vm_compute in fold_left add_arena_routine move_helpers storage_seed.
Lemma move_checked:arena_check move_calls(function_body guestFn_move_ether)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem move_start_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_move_ether,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) move_helpers storage_seed (storage_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ move_checked s t _ M Sp Run Logic.I).
Qed.
Definition move_keys:=List.map strlit ["ev";"cur_cont";"frame_mem_ptr";"evm_empty"].
Definition move_names:=Eval vm_compute in member_name(call_closure 5000 [](QcO.callees(function_body guestFn_move_ether))).
Lemma move_closed:forallb(fun key=>forallb(entry_ok key move_names)(functions guestAst) &&
keeps_key key move_names(function_body guestFn_move_ether))move_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma move_start_keys {F}(s t:state 64 F)r:
code s=guest_table ->evaluate(function_body guestFn_move_ether,s)=(r,t) ->
forall key,List.In key move_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)move_closed key K)as H;apply andb_true_iff in H as(A & B).
exact(run_keeps_key key move_names A (function_body guestFn_move_ether,s) C B r t Run).
Qed.
End Qb5P.

Module QcpC.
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
Import QYQ QaEr Qahh QfE QY QT Qah QHp Qbb Qq1 QQ QJ Qag Qqk Qqy QN Qha Qlm Qad QaS.
Import Qab Qak Qas QaL5 QaL6 Qc1 Qaq Qa4 Qai Qex Qac Qan Qaa QG Qbg QaK.
Import Q8L QaAN QaxM Qor QaW Qxu Qt6 Qbk QZ.
Import QaIQ Qel Qr4 QUg QoT QS8 Qrc Qpr Qaf QdM QeM QeT Qc8 Qbt.
Import Qb5O QgM QaQZ Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qb5P Qct QdP QbM.
Theorem startup_move_stack {F}(en x t:state 64 F) ev rec site args body ls rt r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell) ->
reached prologue en site x ->calls_here site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
startup_stack x ev rec ->startup_stack t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow (Ev & R & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x t (strlit "move_ether") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Fn:body=function_body guestFn_move_ether)by(rewrite(Qc8.entry_body x _ _ _ _ _ (proj1 Mx) Enter);reflexivity).
subst body.
pose proof(move_start_keys (set_locals ls(dec_clock x)) t _ (proj1 Mx) Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->gas_cell t ev i=gas_cell x ev i).
{ intros i H;unfold gas_cell;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Ev;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(move_start_scratch(set_locals ls(dec_clock x)) t top rv Mx Top Run).
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcpC.

Module QaT2.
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
Import QYQ QaEr Qahh QfE QY QT Qah QHp Qbb Qq1 QQ QJ Qag Qqk Qqy QN Qha Qlm Qad QaS.
Import Qab Qak Qas QaL5 QaL6 Qc1 Qaq Qa4 Qai Qex Qac Qan Qaa QG Qbg QaK.
Import Q8L QaAN QaxM Qor QaW Qxu Qt6 Qbk QZ.
Import QaIQ Qel Qr4 QUg QoT QS8 Qrc Qpr Qaf QdM QeM QeT Qc8 Qbt.
Import Qb5O QgM QaQZ Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qb5P Qct QdP QbM.

Import QcpC Qef QaH Qgh Qc5 QbE Qam Qd4.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition startup_move_regions:=forall site args x ls rt rv y,
calls_here site(strlit "move_ether")args ->reached prologue en site x ->
QJ.entry_call x(strlit "move_ether")args(function_body guestFn_move_ether)ls rt ->
evaluate(function_body guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
(forall i,i=152 \/i=160 ->gas_cell y msg i=gas_cell x msg i) /\
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory y addr=memory x addr.

Theorem linked_move_regions:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell) ->
startup_move_regions ->linked_prologue_writer en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x y (strlit "move_ether") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Fn:body=function_body guestFn_move_ether)by(rewrite(Qc8.entry_body x _ _ _ _ _ (proj1 Mx) Enter);reflexivity).
subst body.
destruct(Regions site args x ls rt rv y Here At Enter Run Time Live)as(Tables & Handles & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Live as(Stack & _ & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;refine(Cells _ _ site x args _ ls rt At Here Enter _ y Run Flow).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;exact(Handles i I). }
split;[exact(startup_move_stack en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold child_access_rows;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(truncate_row_segments x y floor a Ra Dom Byte (fun p n c S=>Keep p n c(or_introl S))).
+ exact(truncate_row_segments x y floor b Rb Dom Byte (fun p n c S=>Keep p n c(or_intror S))).
- unfold child_message_links;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End QaT2.

Module QaPj.
Import QY.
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
Import QG Qmn Qvu Qai Qah Qcm Qcn QdF QJ Qaf QT QN Qak QbS Qav QQ Qaq QeV QaR QaK Qaa Qac QbF Qbf.

Import Qag QU Qab QeO QgT QyM Qfi QcZ Qa5 QeW Qa0 Qas QaQZ QaLr Qsf Qaj QVi Qau Qmi QgM Qef Qct Qa8w Qex Qow QcA.
Import List.
Import ListNotations.
Import QaOr QhA Qjg Qj2 Qjy.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End QaPj.

Module QaLs.
Import QY.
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
Import QG Qmn Qvu Qai Qah Qcm Qcn QdF QJ Qaf QT QN Qak QbS Qav QQ Qaq QeV QaR QaK Qaa Qac QbF Qbf.

Import Qag QU Qab QeO QgT QyM Qfi QcZ Qa5 QeW Qa0 Qas QaQZ QaLr Qsf Qaj QVi Qau Qmi QgM Qef Qct Qa8w Qex Qow QcA.
Import List.
Import ListNotations.
Import QaOr QhA Qjg Qj2 Qjy.
Import QaT2 QaPj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End QaLs.

Module QcYY.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qa3 Qb8 Qa2 Qbh QaH QN Qam Qar Qad Qbe QaS Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import QaJ QccS Qgh Qc5 QbL QbE Qaq QZ QY.
Import List.
Import ListNotations.
Lemma runtime_cells_warm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
(forall hp,heap_ptr_at s hp ->runtime_cells s t bs tx msg hp owns) ->
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory t addr=memory s addr.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.
intros Cells.
pose proof(proj2(Cells hp H)old fresh warm Block Tx Warm Group)as Keep.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)Bready Pb)).

rewrite Aeq,Beq;intros base len addr [Seg|Seg] Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End QcYY.

Module QcYZ.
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
Import alignment.
Import QiE Qiz QT Qsv QnW Qc8 Qav Qax QnY Qak QaO Qa4 Qanm QQ Qai Qdv QgY QKw Qaf Qan QJ QN QG Qis Qad Qay Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition pre_watch(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")
|_=>false end.
Example pre_watch_checks:
forallb(excluded_entry pre_watch arena_family)(functions guestAst)=true /\
forallb(excluded_entry pre_watch init_only)(functions guestAst)=true /\
excludes_site pre_watch init_only first_initializer=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma pre_safe:directly_safe(function_body guestFn_run_precompile).
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma pre_complete:complete_pairs(function_body guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem pre_frontier input ctxt s0 k lower site x args body ls rt r y hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start site x ->calls_here site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->
exists top,heap_ptr_at y top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(prologue_writer_heap_floor x y _ args body ls rt r (w2n hp) C (or_intror(or_introl eq_refl)) Entry
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & Stop & Span).
assert(Fn:body=function_body guestFn_run_precompile)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x (function_body guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1 & C2 & C3).
assert(Ar:guest_arenas x).
{ refine(paired_source_arena pre_watch start x site lower C1 C2 eq_refl eq_refl C3 _ _ M (declaration_base _ _ _ D) U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (evaluate_clock _ _ _ _ Run)(child_clock_bound _ _ _ _ Edge))). }
destruct(arenas_after input ctxt s0 k lower _ y _ r D U P (reached_child _ _ _ _ _ _ At Edge) pre_safe pre_complete Run Flow Time
ltac:(destruct Ar as(h & f & sp & T);exists h,f,sp;exact T))as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Ah & _).
rewrite Stop in Hh;injection Hh as <-;exists top;auto.
Qed.
End QcYZ.

Module QcY0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QY Qah Qc8 QZ QbM Qaq QaK QKY Qa4 Qxd QdP Qjv Qct Qan QJ QN QG.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import ListNotations.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Definition pre_keys:=List.map strlit ["ev";"cur_cont";"frame_mem_ptr";"evm_empty";"scratch_ptr";"bs";"ts"].
Definition pre_list:=List.map strlit ["add_sat";
"alloc";
"be_top_bit";
"bit_length64";
"blake2_g";
"blake2b_f";
"bls_fp_add";
"bls_fp_add_raw";
"bls_fp_decode64";
"bls_fp_encode64";
"bls_fp_eq";
"bls_fp_from_be48";
"bls_fp_from_mont";
"bls_fp_half_can";
"bls_fp_inv";
"bls_fp_inv_raw";
"bls_fp_is_high";
"bls_fp_is_zero";
"bls_fp_lt_raw";
"bls_fp_mul";
"bls_fp_neg";
"bls_fp_pow";
"bls_fp_sgn0";
"bls_fp_shr1";
"bls_fp_sqr";
"bls_fp_sub";
"bls_fp_sub_raw";
"bls_fp_to_be48";
"bls_fp_to_mont";
"bls_g1_add_exec";
"bls_g1_msm_discount";
"bls_g1_msm_exec";
"bls_g2_add_exec";
"bls_g2_msm_discount";
"bls_g2_msm_exec";
"bls_map_fp2_to_g2_exec";
"bls_map_fp_to_g1_exec";
"bls_pairing_exec";
"bn254_g1_add";
"bn254_g1_mul";
"bn254_g1_to_bytes";
"bn254_init";
"bn254_miller_raw";
"bn254_pairing_check";
"bn254_parse_g1";
"bn254_parse_g2";
"bn_divmnu";
"bn_from_be";
"bn_mod";
"bn_mul";
"bn_to_be";
"bswap64";
"buffer_read";
"ceil32";
"charge_gas";
"digits_divmod";
"digits_len";
"digits_to_u256";
"div64by32";
"divmnu";
"ec_add_affine";
"ec_double";
"ec_is_infinity";
"ec_mul2";
"ec_set_affine";
"ec_set_infinity";
"ec_to_affine";
"ecp_add";
"ecp_double";
"ecp_is_inf";
"ecp_linefunc";
"ecp_mul";
"ecp_set_inf";
"fe_add";
"fe_eq";
"fe_is_zero";
"fe_mul";
"fe_mul_small";
"fe_neg";
"fe_set_one";
"fe_set_zero";
"fe_sqr";
"fe_sub";
"fn_inv";
"fn_mul";
"fp12_conj";
"fp12_copy";
"fp12_exp_x";
"fp12_final_exp";
"fp12_frob";
"fp12_inv";
"fp12_is_one";
"fp12_mul";
"fp12_pow_absx";
"fp12_set_one";
"fp2_add";
"fp2_conj";
"fp2_copy";
"fp2_eq";
"fp2_inv";
"fp2_is_zero";
"fp2_mul";
"fp2_mul_xi";
"fp2_neg";
"fp2_pow";
"fp2_scale";
"fp2_set_one";
"fp2_set_zero";
"fp2_sgn0";
"fp2_sqr";
"fp2_sub";
"fp6_add";
"fp6_copy";
"fp6_inv";
"fp6_mul";
"fp6_mul_v";
"fp6_neg";
"fp6_set_one";
"fp6_set_zero";
"fp6_sub";
"fp_add";
"fp_inv";
"fp_mul";
"fp_neg";
"fp_pow";
"fp_reduce";
"fp_sqr";
"fp_sqrt";
"fp_sub";
"fq12_cast";
"fq12_frob";
"fq12_inv";
"fq12_mul";
"fq12_pow_words";
"fq12_reduce";
"fq12_sqr";
"fq12_twist";
"fq2_mul";
"fq_add";
"fq_from_mont";
"fq_inv";
"fq_mul";
"fq_mul_small";
"fq_neg";
"fq_poly_deg";
"fq_poly_submul";
"fq_sub";
"fq_to_mont";
"g1_add";
"g1_copy";
"g1_decode";
"g1_double";
"g1_encode";
"g1_is_inf";
"g1_mul";
"g1_normalize";
"g1_on_curve";
"g1_set_inf";
"g1_subgroup_check";
"g2_add";
"g2_copy";
"g2_decode";
"g2_double";
"g2_encode";
"g2_is_inf";
"g2_mul";
"g2_neg";
"g2_normalize";
"g2_on_curve";
"g2_set_inf";
"g2_subgroup_check";
"heap_mark";
"heap_release";
"is_zero_bytes";
"iso_horner_fp";
"iso_horner_fp2";
"iso_map_g1";
"iso_map_g2";
"keccak256";
"keccak_absorb_block";
"keccak_f1600";
"kzg_decompress_g1";
"kzg_load_g1";
"kzg_neg_scalar";
"kzg_point_evaluation_exec";
"kzg_verify";
"map_fp2_to_g2";
"map_fp_to_g1";
"max";
"memcpy";
"memeq";
"memzero";
"min";
"mod_half";
"mod_sub";
"modexp";
"modexp_gas";
"modinv_bin";
"mul64x64";
"nlz32";
"p256_ec_add_affine";
"p256_ec_double";
"p256_ec_mul2";
"p256_fp_add";
"p256_fp_mul";
"p256_fp_reduce";
"p256_fp_sqr";
"p256_fp_sub";
"p256_on_curve";
"p256_set_affine";
"p256_set_infinity";
"p256_verify";
"pair_accumulate";
"pair_addition_step";
"pair_doubling_step";
"pair_ell";
"pair_miller_loop";
"pre_alt_bn128_add";
"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";
"pre_blake2f";
"pre_bls_g1_add";
"pre_bls_g1_msm";
"pre_bls_g2_add";
"pre_bls_g2_msm";
"pre_bls_map_fp2_to_g2";
"pre_bls_map_fp_to_g1";
"pre_bls_pairing";
"pre_ecrecover";
"pre_identity";
"pre_kzg_point_evaluation";
"pre_modexp";
"pre_p256verify";
"pre_ripemd160";
"pre_sha256";
"ripemd160";
"ripemd160_block";
"rmd_f";
"rmd_k";
"rmd_kp";
"run_precompile";
"sat_word";
"secp256k1_address_of_point";
"secp256k1_decompress_r";
"secp256k1_ecrecover";
"secp256k1_recover";
"sha256";
"sha256_block";
"sha256_finish";
"sha256_state_init";
"st_be32";
"st_be64";
"st_le32";
"st_le64";
"swu_g1";
"swu_g2";
"swu_sqrt_division_fp";
"swu_sqrt_division_fp2";
"trap_with";
"u256_add";
"u256_add_carry";
"u256_bit";
"u256_bit_length";
"u256_divmod";
"u256_eq";
"u256_fits_word";
"u256_from_be";
"u256_is_zero";
"u256_limb";
"u256_lt";
"u256_mod";
"u256_mul_full";
"u256_mulmod";
"u256_sub";
"u256_to_be32";
"u256_to_digits";
"udivmod";
"words_of"].

Import Ascii.
Fixpoint pre_eq (x y:list ascii):bool:=
match x,y with
|[],[]=>true
|h::xs,k::ys=>if Ascii.eqb h k then pre_eq xs ys else false
|_,_=>false end.
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))pre_list.
Lemma pre_closed:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&
keeps_key key pre_names(precompile_dispatch))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pre_start_keys {F}(s t:state 64 F)r:
code s=guest_table ->evaluate(precompile_dispatch,s)=(r,t) ->
forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)pre_closed key K)as H;apply andb_true_iff in H as(A & B).
exact(run_keeps_key key pre_names A (precompile_dispatch,s) C B r t Run).
Qed.

Local Opaque guestAst guest_table evaluate.
Theorem startup_precompile_stack input ctxt s0 k site x child rec args b ls rt outcome y:
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
code x=guest_table ->reached QG.entry_call (set_clock k s0) site x ->
calls_here site (strlit "run_precompile") args ->
QJ.entry_call x (strlit "run_precompile") args b ls rt ->
startup_stack x child rec -> frame_record child ->
evaluate (b,set_locals ls (dec_clock x))=(outcome,y) -> finish_or_error outcome ->
startup_stack y child rec.
Proof.
intros D Code At Call Entry (Active & Cur & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest) Fr Run Flow.
assert (Body : b=precompile_dispatch).
{ rewrite (Qc8.entry_body x _ _ _ _ _ Code Entry); reflexivity. }
subst b.
pose proof(pre_start_keys (set_locals ls(dec_clock x)) y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->gas_cell y child off=gas_cell x child off).
{ intros off Off.
assert (Above : scratchStart<=w2n (child+n2w off)%w).
{ destruct Fr as (Bottom & Roof & _); change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by (change (dimword 64) with 18446744073709551616; lia); lia. }
exact(initialized_dispatch_keeps_observed_cell input ctxt s0 k site x args ls rt child (child+n2w off)%w
outcome y D At Call Entry Active Fr Above (or_intror (ex_intro _ off (conj (or_intror Off) eq_refl)))
(modexp_division_frame _ Above) Run Flow). }
unfold active_child in Active;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End QcY0.

Module Qa53.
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
Import Qaw Qas Qgh Qc5 Qc8 QZ Qaq Qak Qa4 QaQZ QgM QQ Qai Qjv Qex Qaf Qan QJ QbE Qaa QcYY QccS QN Qam Qar QG QcYZ Q5m QcY0 Qad Qd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Pre.
Context (en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition startup_pre_cells:=forall site args x ls rt r y hp,
calls_here site(strlit "run_precompile")args ->reached prologue en site x ->
QJ.entry_call x(strlit "run_precompile")args precompile_dispatch ls rt ->
evaluate(precompile_dispatch,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->
lower<=clock y ->linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
heap_ptr_at x hp ->
runtime_cells x y bs tx msg hp (message_table_regions bs pl rows n bo arr tx log builder fence first).

Theorem linked_pre_regions input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prologue en ->frame_record ev ->
startup_pre_cells ->linked_prologue_writer en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(reached_trans _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Rx)as Cx.
assert(Fn:body=precompile_dispatch)by(rewrite(Qc8.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack & Tables & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(runtime_cells_warm x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables
(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links)
(fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(pre_frontier input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(pre_start_keys (set_locals ls(dec_clock x)) y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;exact(reached_precompile_handle input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter (proj1 Stack) Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;apply(proj1 Frame);right;right;unfold contained_word.
destruct Tables as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & Top & First & _).
pose proof(w2n_lt h);rewrite frame_slot_offset by lia;lia. }
split;[exact(startup_precompile_stack input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj (runtime_cells_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span
(Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte Frame)(conj _ _)).
- exists floor;unfold child_access_rows;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(truncate_row_segments x y floor a Ra Dom Byte (fun p n c S=>Keep p n c(or_introl S))).
+ exact(truncate_row_segments x y floor b Rb Dom Byte (fun p n c S=>Keep p n c(or_intror S))).
- unfold child_message_links;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
End Qa53.

Module QaL9.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End QaL9.

Module QbbO.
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
Import Qaw Qas Qgh Qc5 Qc8 QZ Qaq Qak Qa4 QaQZ QgM QQ Qai Qjv Qex Qaf Qan QJ QbE Qaa QcYY QccS QN Qam Qar QG QcYZ Q5m QcY0 Qad Qd4.
Import Qa53 Qnq QaWw QdM Qbh QaH Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Pre.
Context (en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).

Theorem root_precompile_cells input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) prologue en ->frame_record ev ->
startup_pre_cells en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time (Stack & Tables & _) Ptr.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(paid_dispatch_word input ctxt s0 k en (set_locals ls(dec_clock x)) ev bs hp addr r y D Root Visit (proj1 Stack) Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr [[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg [Low End].
destruct(proj1 Group row I)as(Ready & Apart).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(table_segment_above_prefix x hp row bs base len Ready Seg (Apart _ _ base len Prefix Seg)).
destruct Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Upper).
apply Keep;lia.
Qed.
End Pre.
End QbbO.

Module QaOs.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End QaOs.

Module QbAQ.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdh Qac Qad Qae.
Open Scope N_scope.


Import QaQ Qad.
Import QOC QkL Qqy.

Import Qafi QatA QxP.

Lemma reservation_rebase {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:
runtime_tables_owning x bs tx msg fence first owns ->heap_ptr_at x hp ->
w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->
w2n first'+88<=w2n hp ->runtime_tables_owning x bs tx msg fence' first' owns.
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & _ & _ & _ & _ & Rest) Ptr A B C D.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End QbAQ.

Module Qbn7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QIB QT Qyj QU Qap Qak Q1x Q3C Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Q0B Qaf Qan QJ Qbt Qaa QN Qha QG Qaz Qbv Qao QVx.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qp3 Q3L QY Qaq Qbz QaK Qex QNq QoT QeN QdM Qd7 QPT Qb7 Qag.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qac QLi QXm Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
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
Import Qbh Qcci QbAQ Qj2 Qaw QaH.
End Qbn7.

Module Qawm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qaj QeN Qbc QcO Qat QoT Qex Qaf Qan QJ QbJ QN.

Import extra.
Import Q3M QbvW QU2 Qqj.
Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](QcO.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(excluded_entry move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.


Local Lemma zero_test_entry {F}(s:state 64 F) body ls rt:
code s=guest_table ->
QJ.entry_call (set_var(strlit "v")zero_value s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
body=function_body guestFn_u256_is_zero /\FLOOKUP ls(strlit "a")=Some zero_value.
Proof.
intros C (vs & Args & Lookup & _).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")zero_value s))[Var Local(strlit "v")]=Some[zero_value]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _;split;reflexivity|discriminate Lookup].
Qed.

Local Lemma zero_guard_no_move {F}(s caller:state 64 F)site:
code s=guest_table ->eval s transfer_value=Some zero_value ->
reached guarded_transfer s site caller ->move_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_move_away_from_transfer_branch as(Closed & _).
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb [One;One;One;One])transfer_value
(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s transfer_value=Some _|-_=>rewrite V in Eq;injection Eq as <- end.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(p & u & Edge & Within)];[discriminate Move|].
cbv beta iota delta [guarded_transfer prologue_prefix prologue guestFn_frame_prologue function_body body] in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & _)end.
pose proof(excluded_reach move_site dispatch_name Closed (function_body guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")zero_value s))) site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & Arg)end.
match goal with E:evaluate(function_body guestFn_u256_is_zero,?st)=_|-_=>
rewrite(zero_test_run st Arg)in E;injection E as <- <- end.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(p' & u' & Branch & Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>
cbn [eval set_var set_locals locals] in E;rewrite FLOOKUP_UPDATE in E;
destruct(decide(strlit "z"=strlit "z"))in E;[injection E as <-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;
pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.

Theorem quiet_excludes_move_ether {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag & Field & [->|Value]).
{ exact(zero_transfer_excludes_move_ether en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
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
assert(V:eval s transfer_value=Some zero_value).
{ unfold transfer_value;cbn [eval];rewrite(increment_eval s (strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached (if ?test then _ else _) _ _ _=>destruct test in After end.
+ exact(zero_guard_no_move s caller site Code V After Move).
+ pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach move_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Qawm.

Module QbqO.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End QbqO.

Module Qbty.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Import QbqO QhA Qjg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qbty.

Module Qbn8.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qa3 Qb8 Qa2 Qbh QaH QN Qam Qar Qad Qbe QaS Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import QaJ QccS Qgh Qc5 QbL QbE Qaq QZ QY.
Import List.
Import ListNotations.

Import Qjm Qbk QaD Qqy.

Import QaRK QwC Qef.
Lemma stable_warm_linked {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
stable_warm s t msg ->
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory t addr=memory s addr.
Proof.
intros((hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _) &
(floor & Access) & Links)(_ & _ & _ & Keep).
destruct(rollback_warm_members s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> & _).
destruct(Keep hp Ptr)as(stop & _ & _ & W).
specialize(W [a;b] Rows (fun r I=>proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))).
intros base len addr [Seg|Seg] Word.
- exact(W a (or_introl eq_refl) base len addr Seg Word).
- exact(W b (or_intror(or_introl eq_refl)) base len addr Seg Word).
Qed.
End Qbn8.

Module QcY1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QaO7 QaBA QatA Qbbz QaY8 QT Qyj QU QdM Qap Qak QHp Qq1 QaE Qcmg QQ QcP Qa6 QeT QaWs Qab Qai QeM Qaf QJ Qaa QN Qha QG Qaz Qbv Qao QVx.
Import Qafi QxP Qa67 QRy QaxO.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import QaRK Qbk Qad.
End QcY1.

Module Qbtz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QIB QT Qyj QU Qap Qak Q1x Q3C Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Q0B Qaf Qan QJ Qbt Qaa QN Qha QG Qaz Qbv Qao QVx.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qp3 Q3L QY Qaq Qbz QaK Qex QNq QoT QeN QdM Qd7 QPT Qb7 Qag.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qac QLi QXm Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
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
Import Qbh Qcci QbAQ Qj2 Qaw QaH.

Import QaRK QcY1 QwE.
End Qbtz.

Module Qa15.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q2U QxN Qcb QKm Qbb Qbr QdW QaV Qdc Qah QG Qaf QJ QQ QT QN Qaz Qbv QaE QfE Qav Qak QaH Qae Qex QwE Qha Qq1 QY Qh4 Qa6 QcL.
Open Scope N_scope.
Local Opaque evaluate.

Import Qj2 Qap.


Import Qs0.
Definition address_index_at {F}(en:state 64 F) msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\gas_cell en msg 16=panSem.Word sender /\
gas_cell en msg 32=panSem.Word recipient /\
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) /\(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient) /\
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Definition address_index_rows {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
gas_cell en msg 16=panSem.Word sender /\gas_cell en msg 32=panSem.Word recipient /\
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) /\(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient).

Theorem initialized_address_index_rows input ctxt s0 k en msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue en ->address_index_rows en msg ->address_index_at en msg.
Proof.
intros D start At(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & recipient &
Live & Journal & From & To & Sender & Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.QxN.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good prologue_requires_initialization At)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Msg & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & G & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End Qa15.

Module QdwU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qaw Qfy Qbl QY QT Qbwx QaKE Qani Qax QcS QbcQ QQ Qa6 QcO QeT Qab QeM QNU Qaf Qan QaqN QJ QhL Qag QaH QN Qam QaRK QccU Qbte QccT Qaz Qbv QaJ Qad Qgo Qao Qxt QaS Qwx.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](QcO.callees clear_storage).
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

Theorem stable_clear_prefix {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
stable_warm en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.

set(P:=fun s=>stable_warm en s msg).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(stable_warm_trans en s t msg Cov (stable_warm_data s t msg (f_equal fst Data)(f_equal snd Data) Dom Byte)). }
assert(Seed:P en)by exact(stable_warm_frame en en msg eq_refl).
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

pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
refine(stable_warm_trans en z t msg (Same s z eq_refl eq_refl eq_refl Live) _).
refine(stable_warm_set z t bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
storage_mark_row tab key (n2w 1) ret Tables _ (or_introl(conj MemberMark Field))
(path_mapped _ _ _ _ Map Entered) T K V Run).
right;auto.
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

exact(stable_warm_trans en z t msg (Same s z eq_refl eq_refl eq_refl Live)
(stable_warm_owned z t bs pl rows n bo arr tx log builder msg fence first hp hp (block_key_address bs) 64
Tables Ptr Stop (N.le_refl _) Buffer (proj2 Order) Domain Byte Writes)).
Qed.
End QdwU.

Module QdwV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QY QT QU QZ QQ QkL Qia Qi4 QaH QN Qam Qar QeS QaRK QaJ Qad Qbe QaS.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Local Opaque evaluate guest_table.
Theorem stable_warm_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->stable_warm s t msg.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Member Slot M T Run.
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & target & post & Fresh & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.

assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(runtime_delete_writes s t target hp ret (proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c & k & Hit & [Lo Hi]).
assert(Owner:message_table_regions bs pl rows n bo arr tx log builder fence first fence (w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U) _ _ c k Owner Hit)as Sep.
unfold segment_apart in Sep;rewrite frame_slot_offset in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M) Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ Binding Warm Live (fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:table_address target<>table_address r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }

apply Keep;intros(c & k & Hit & [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold segment_apart in Sep;unfold contained_word in Cell;lia.
Qed.
End QdwV.

Module QdwW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qaw QY QT QL9 QaE Qfx QQ QRa Qab Qbd QJ QhL QaCr QaH QaRK QdwV QccU Qbte QaJ Qgo Qxt QaS.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem stable_jdel {F}(en s t:state 64 F)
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
stable_warm s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(stable_warm_data s t msg (f_equal fst Early)(f_equal snd Early) Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).

refine(stable_warm_trans s z t msg _ (stable_warm_trans z last t msg _ (stable_warm_frame last t msg Exit))).
+ exact(stable_warm_owned s z bs pl rows n bo arr tx log builder msg fence first hp stop log journal_bytes Layout Ptr Stop (proj1 Span)
Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia))).
+ exact(stable_warm_delete z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value
Tables Member Slot (path_mapped _ _ _ _ Map Seen) T Eval).
Qed.
End QdwW.

Module QcD0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaO7 QbDU QatA QY QT QaKE QaE QQ Qa6 QNU QhL Qac Qag QaH Qaz QaTL Qbv QaJ Qgo Qxt QaS Qwx.
Import Qafi QxP Qa67 QRy QaxO.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Import QaRK Qbte QdwU QdwW.
Theorem stable_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
stable_warm en t msg.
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
exact(stable_warm_data en t msg (f_equal fst Early)(f_equal snd Early) Domain Byte).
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

refine(stable_warm_trans en caller t msg _ (stable_warm_trans caller z t msg (stable_warm_frame caller z msg Entry)
(stable_warm_trans z last t msg _ (stable_warm_frame last t msg Exit)))).
+ exact(stable_clear_prefix en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(stable_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End QcD0.

Module QcY2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl QaUM Qjw Qa7c Qc1 Qafi QT QbiK QU QaE QQ Qa6 Qab QNU QhL Qac Qag QdL Qazi QaSC QaH QN Qam Qaz Qbv QaJ Qgo Qxt QaS Qwx.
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


Import Qs0 Qbqq QaRK Qbte QcD0.
Theorem reserved_address_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->reserved_address_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
stable_warm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
preserves_reservations en st bs tx msg fence first /\
stable_warm en st msg).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Pass & Warm);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
exact(stable_warm_trans en u v msg Warm (stable_warm_data u v msg (f_equal fst Data)(f_equal snd Data) Dom Byte)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Warm).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr (reserved_address_key_keep en u _ _ _ _ _ _ Pass CK) Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(stable_warm_trans en u v msg Warm KeepMessage).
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
{ intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(stable_warm_trans en u v msg Warm (stable_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj (fun _ H=>H)(stable_warm_frame en en msg eq_refl))))))).
Qed.
End QcY2.

Module QdwX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl QaUM Qbs4 QatA QY QT Qa23 QU QaE QQ Qa6 Qab QNU QJ QhL Qac Qag QdL Qazi QaSC QaH QCh QN Qar Qaz Qbv QaJ Qad Qgo Qxt QaS Qwx.
Import Qafi QxP Qa67 QRy QaxO.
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


Import QaRK QccU QcD0.
Theorem stable_modify_commit {F}(en t:state 64 F)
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
stable_warm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
stable_warm en st msg).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (stable_warm_trans en u v msg Cov (stable_warm_data u v msg (f_equal fst Data)(f_equal snd Data) Dom Byte)))))).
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
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (stable_warm_trans en u v msg Cov _))))).

exact(stable_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (stable_warm_trans en u v msg Cov _))))).
exact(stable_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (stable_warm_data en en msg eq_refl eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End QdwX.

Module QdwY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbIn QatA Qa5K QT QyY Qyj QU QaE QQ Qa6 Qab QJ QhL QaH Qha Qaz Qbv Qgo Qxt QaS Qwx QaG4.
Import Qafi QxP Qa67 QRy QaxO.
Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Import Parameters.

Import QaRK QdwX.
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
End QdwY.

Module QcY3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl QaUM Qbbz Qjw QbAi Qa5O Qa7c Qa5K Qafi QT Qyj QU QaE QQ Qa6 Qab QNU QJ QhL Qac Qag QdL Qazi QaSC QaH QN Qha Qaz Qbv QaJ Qgo Qxt QaS Qwx QaG4.
Open Scope N_scope.


Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).


Import QaRK Qs0 QcY2 QdwY Qc1.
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
End QcY3.

Module QcD1.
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
Import Qdu QaA Qb7 Qas QY QT QU Qap QZ Qak QL8 QLv QD4 Qgn QGZ QQ QcP Qtl Qp3 QGz QTk Qab Qai Qhy QJ Qg2 Qac QkL Qaa Qnq QaH Qqy QFw QN QG QaRK Qbte Qad.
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
Variable builder:Qas.builder_region.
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
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
End QcD1.

Module QcY4.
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
Import QkH QaBA QaDe QaxO QT QU Qap Qq1 Qi5 QcP Qp3 QTk Qai QJ Qaa Qbh QaH QN Qha QG QaRK Qbte QcD1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(function_body guestFn_get_account).
Theorem stable_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(account_block_key_frame_k s en bs key Fr Bl)as Be.
split.
+ exact(proj1(optional_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L _ L)).
+ exact(located_optional_stable s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L Read).
Qed.
End QcY4.

Module QdwZ.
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
Import Qdu Qa5I QaH3 QT QU Qap Qak QGZ QQ QcP Qab Qai QJ Qpa Qaa QaH QFw QN Qar QG QaJ Qbe QaS.
Import QY Qad Qay4 QaDe QbbG QavW QbnS Qg2 Qac Qbh QyD.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QaRK Qbte QcD1.
Theorem resident_optional_stable origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
End QdwZ.

Module QcY5.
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
Import QkH QaBA QaDe QaxO QT QU Qap Qq1 Qi5 QcP Qp3 QTk Qai QJ Qaa Qbh QaH QN Qha QG QaRK Qbte QcD1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(function_body guestFn_get_account).
Import QdwZ Qa3b Qpa.
Theorem stable_resident_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ At Here)as Visit.
pose proof(table_resident_key_frame s en tx 8 20 key Fr Tx)as Te.
pose proof(table_resident_key_frame s en bs 72 20 key Fr Bl)as Be.
split.
+ exact(proj1(resident_relocation input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L _ L)).
+ exact(resident_optional_stable s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia) Floor key Te Be (Ad key Addr) L Read).
Qed.
End QcY5.

Module QbI8.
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
Import QkH QaO7 QatA Qjw Qbk6 QaY8 QxP Qa3b Qafi QT QU Qax Qap Qcv QbR QHp QcP Qf2 Qai QgR Qaf QJ Qag Qcf Qaa QN Qha QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qs0.
Theorem reserved_account_frames input ctxt initial k (s t:S) ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=function_body guestFn_get_account in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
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
pose proof(Qaa.reached_trans _ _ _ _ _ _ Site At)as Visit.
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
End QbI8.

Module QcY6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QaO7 QaBA QatA Qa9U Qjw QbgK Qavz QaY8 QaxO QxP Qc1 Qafi QT Qyj QU QdM Qap Qak QHp Qq1 QaE QQ QcP Qa6 QeT QaWs Qab Qai QeM Qaf QJ Qaa QN Qha QG Qaz Qbv Qao QVx.
Open Scope N_scope.


Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.

Import Qbk Qad QaRK Qbte Qs0 QcY3 QcY4 QcY5 QbI8.
Theorem stable_key_move input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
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
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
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
End QcY6.

Module Qbn9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QIB QT Qyj QU Qap Qak Q1x Q3C Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Q0B Qaf Qan QJ Qbt Qaa QN Qha QG Qaz Qbv Qao QVx.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qp3 Q3L QY Qaq Qbz QaK Qex QNq QoT QeN QdM Qd7 QPT Qb7 Qag.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qac QLi QXm Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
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
Import Qcci Qj2 Qaw.

Import QaRK QcY1 QwE.

Import Qs0 QcY6 Qa15 QbAQ Qc1 QE8 QaH Qbh QaQ Qad.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prologue en ->active_child en ev ->frame_record ev ->
gas_cell en ev 112=panSem.Word msg ->address_index_rows en msg ->
calls_here site(strlit "move_ether")args ->reached prologue en site x ->
QJ.entry_call x(strlit "move_ether")args move ls rt ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
stable_warm x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(initialized_address_index_rows input ctxt s0 k en msg D Pro Index)
as(block & pl' & rows' & n' & bo' & arr' & transaction & journal & builder' & fence' & first' & sender & recipient &
Live & Sponge & From & To & SR & RR & Order & Buffer & Before & After & Journal & Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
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
End Qbn9.

Module QaQ0.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Import QbqO QhA Qjg.
Import Qbty Qbn8 Qbtz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa15 Qbn9 QaRK.
End QaQ0.

Module QbqP.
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
Import QG QT QN QJ Qaf Qab QQ Qak Qav QbS QeW Qvi QVj Qrw Qai QbJ Qay Qio Qwo Qdd QeO QSN Qjl QbM QY Qbm Qcz QyM QU QZ QaR Qbp QkT Qex.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaq Qhe.
Definition opened_child_layout {F}(t:state 64 F) child:=
frame_record child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import Qanx QY QaK.
Theorem opened_root_pointer input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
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
assert(Visit:reached QG.entry_call start frame_open_body en).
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
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
intros m Mx;unfold has_word in Mx,Arg;rewrite Mx in Arg;injection Arg as <-.
destruct(heap_message_record_layout en t parent (n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)
as(ev & rec & E & Active & Current & Gap & Cells & Value & _).
injection E as <-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End QbqP.

Module QbAR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHg Qa4 QZf QmU Qjv Qbl Qag Qce Qd2 Qk9 QeR Qbt QHA QbC Qca Qaq Qfc QaC QaI Qaj QY QU Qcm Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbK QcD Qc7 Qao.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qaiu QaK QaNm Qeg Q1Z Qbz Qak Qaa QaO Qai Qay QcP.

Import QaR Qfa QSK QF6 QqG Qua QaUI QQp QaRu Qet QhA QSX QhK QmU QC9 Qoj Q7F Q4r Qca QK3 QJ Qan Qk9 QZ Qav QaAF QbC Qag.


 
Import Qjg QCD Qzh.

Import QaaZ QeW QyM QbqP QeO QgT Qct QaN QaF Qc6.

Import Qae Qs0 Qa15 QHp Qbk Qad QxP Qbg Qha Qq1 Qac.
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
End QbAR.

Module QaSP.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Import QbqO QhA Qjg.
Import Qbty Qbn8 Qbtz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa15 Qbn9 QaRK.
Import QaQ0 QbAR Qbs Qbg.
End QaSP.

Module QaT3.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Import QbqO QhA Qjg.
Import Qbty Qbn8 Qbtz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa15 Qbn9 QaRK.
Import QaQ0 QbAR Qbs Qbg.
Import QHg Qa4 QZf Qjv Qbl Qce Qd2 QeR Qbt QHA Qaq Qfc QaC QaI Qaj QY QU Qcm Qah Qaf Qab QQ Qbo QG QN QT QbK QcD Qc7 Qao.

Import Qaiu QaK QaNm Qeg Q1Z Qbz Qak Qaa QaO Qai Qay QcP.

Import QaR Qfa QSK QF6 QqG Qua QaUI QQp QaRu Qet QhA QSX QhK QmU QC9 Qoj Q7F Q4r Qca QK3 QJ Qan Qk9 QZ Qav QaAF QbC Qag.


 
Import Qjg QCD Qzh.

Import QaaZ QeW QyM QbqP QeO QgT Qct QaN QaF Qc6.

Import QaSP.
End QaT3.

Module QaUV.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Import QbqO QhA Qjg.
Import Qbty Qbn8 Qbtz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa15 Qbn9 QaRK.
Import QaQ0 QbAR Qbs Qbg.
Import QHg Qa4 QZf Qjv Qbl Qce Qd2 QeR Qbt QHA Qaq Qfc QaC QaI Qaj QY QU Qcm Qah Qaf Qab QQ Qbo QG QN QT QbK QcD Qc7 Qao.

Import Qaiu QaK QaNm Qeg Q1Z Qbz Qak Qaa QaO Qai Qay QcP.

Import QaR Qfa QSK QF6 QqG Qua QaUI QQp QaRu Qet QhA QSX QhK QmU QC9 Qoj Q7F Q4r Qca QK3 QJ Qan Qk9 QZ Qav QaAF QbC Qag.


 
Import Qjg QCD Qzh.

Import QaaZ QeW QyM QbqP QeO QgT Qct QaN QaF Qc6.

Import QaSP.
Import QaT3 QSy Qr0.
End QaUV.

Module QaVH.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Import QbqO QhA Qjg.
Import Qbty Qbn8 Qbtz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa15 Qbn9 QaRK.
Import QaQ0 QbAR Qbs Qbg.
Import QHg Qa4 QZf Qjv Qbl Qce Qd2 QeR Qbt QHA Qaq Qfc QaC QaI Qaj QY QU Qcm Qah Qaf Qab QQ Qbo QG QN QT QbK QcD Qc7 Qao.

Import Qaiu QaK QaNm Qeg Q1Z Qbz Qak Qaa QaO Qai Qay QcP.

Import QaR Qfa QSK QF6 QqG Qua QaUI QQp QaRu Qet QhA QSX QhK QmU QC9 Qoj Q7F Q4r Qca QK3 QJ Qan Qk9 QZ Qav QaAF QbC Qag.


 
Import Qjg QCD Qzh.

Import QaaZ QeW QyM QbqP QeO QgT Qct QaN QaF Qc6.

Import QaSP.
Import QaT3 QSy Qr0.
Import QaUV.
End QaVH.

Module QaUW.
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
Import QlA QaP2 Qc1 QY QnR Qq1 QRw QhL QbL QOH Qpa QaH QaQ Qar QaJ Qad Qbe QaS.
Open Scope N_scope.





Import Qbh QaX Qs0 QbI QcT Qam QIa.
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
End QaUW.

Module QaNA.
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
Import Qas QY Qsf QU Qaq QaLs Qa0 Qef Qfi QaR QcZ Qai Qex Qct QJ Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG QaT2 Qa53.
Import QaL9 QbbO.
Import Qaf QT QaOs Qbn7 Qj2 Qqj Qawm Qan QgM Qam Qar Qaa QQ QaK.
Import QbqO QhA Qjg.
Import Qbty Qbn8 Qbtz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa15 Qbn9 QaRK.
Import QaQ0 QbAR Qbs Qbg.
Import QHg Qa4 QZf Qjv Qbl Qce Qd2 QeR Qbt QHA Qaq Qfc QaC QaI Qaj QY QU Qcm Qah Qaf Qab QQ Qbo QG QN QT QbK QcD Qc7 Qao.

Import Qaiu QaK QaNm Qeg Q1Z Qbz Qak Qaa QaO Qai Qay QcP.

Import QaR Qfa QSK QF6 QqG Qua QaUI QQp QaRu Qet QhA QSX QhK QmU QC9 Qoj Q7F Q4r Qca QK3 QJ Qan Qk9 QZ Qav QaAF QbC Qag.


 
Import Qjg QCD Qzh.

Import QaaZ QeW QyM QbqP QeO QgT Qct QaN QaF Qc6.

Import QaSP.
Import QaT3 QSy Qr0.
Import QaUV.

Import alignment.
Import QaVH QaUW QbAQ QIb QaS Qgo Qxt Qgn Qad.
End QaNA.

Module QaVI.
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
Import Qas QY QT Qsf QU Qk9 Qaq QaO Qgn QauY QaNA Qa0 Qef QgM Qr0 Qfi QaR QcZ Qd2 Qex Qct Qqj Qan QJ Qbt Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG Qa15 Qgo Qxt QaS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qdp.
End QaVI.

Module QJ4.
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
Import Qas QY QT Qsf QU Qk9 Qaq QaO Qgn QauY QaNA Qa0 Qef QgM Qr0 Qfi QaR QcZ Qd2 Qex Qct Qqj Qan QJ Qbt Qac Qag QyM Qcn Qa5 QeW QeO QgT Qow QN QG Qa15 Qgo Qxt QaS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qdp.

Import QaVI Qzr Qa0M.

Import QQ Qak QapR Qav Qai.
Definition admission_index_step (start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs /\(caller_table_links m ->caller_table_links env).
End QJ4.

Module QcpD.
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
Import QG Qai QdF QJ QN Qak QbS.
Import Qaq QaR QaK Qaa QbF QbA Qb1.
Import Qeq QaO Qjy QhA Qjg QiS.
Import Qj2 Qcu Qbs QbJ QqB.
Import Qmi Qao8 QsF QJ4.
Import QAW Qm7 QAH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Theorem rows_from_warm_head (start:state 64 HostMemory.HostMemory) cut:
bb_aw_head start(cut+1) ->
forall head pre child,reached QG.entry_call start driver head ->Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->
cut+1<=clock pre ->active_child(dec_clock pre)child ->nested_child_rows(dec_clock pre)child.
Proof.
intros Warm head pre child At Past On Time Ev.
pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head pre Past))as Ck.
destruct(Warm head At ltac:(lia))as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
exact(active_warm_rows bs pl rows n bo arr tx log builder msg fence first (dec_clock pre) child Ev
(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head (cut+1) Mh Seed Fin Oth pre Past On Time)).
Qed.
 
End QcpD.

Module QafB.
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
Import QY QbF QbA Qac QG QN QQ.
Import Qaq QZ QaK QaR QJ Qaf Qaa.
Import QdF QbJ QcX QbH Qqb QqB QxG.
Import Qbs Qtc QeP Qdg Qak Qav Qai.
Import Qae QbS QNJ QHe QrR QiO QaO.
Import QbE QSm QnS QaZ Qcu Qvy.
Import QiS Qabc QWe QmC Qgz QBT.
Import QIw QsF QcpD QAH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma call_takes_tick {F}p(s:state 64 F)q u:child_run p s q u ->forall kind f args,p=panLang.Call kind f args ->clock u+1<=clock s.
Proof.
intros R kind0 f0 args0 E.
destruct R as[| | | |kind f args s body ls rt Ent| | | |dst tag key h f args s body ls rt exn u sh Ent Run Shape Eq Valid| ];try discriminate E.
- pose proof Ent as(vs & Get & Look & Tick);change(clock s-1+1<=clock s);lia.
- pose proof Ent as(vs & Get & Look & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock u<=clock s-1)in Le;change(clock u+1<=clock s);lia.
Qed.
 
Theorem head_finish_record_next input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(lower+1) ->executing_frame_records start ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start QcX.finish_body fin ->lower<=clock fin ->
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
 
Theorem next_heads_supply_pairs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
output_pair_checks start ->(forall lower,unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->rollback_heads_from start(lower+1)) ->executing_frame_records start ->checked_live_saved_pairs start.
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
 
Definition rollback_heads_above (start:T)(cut:N):Prop:=
bb_aw_head start(cut+1) /\rollback_heads_from start(cut+1) /\clean_creation_effects start cut.
 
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
 
Theorem above_heads_supply_inputs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
output_pair_checks start ->
(forall lower,unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->rollback_heads_above start lower) ->
executing_frame_records start ->checked_live_saved_pairs start /\rollback_heads_from start 0.
Proof.
intros D start Out Timed Records.
pose proof(next_heads_supply_pairs input ctxt s0 k D Out (fun lower U P=>proj1(proj2(Timed lower U P))) Records)as Pairs;split;[exact Pairs|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Pairs))as[U P].
destruct(narrow_pair_history QG.entry_call start 0 1 ltac:(lia) U P)as(U1 & P1).
exact(heads_from_above_zero start (proj1 M) (Timed 0 U1 P1)).
Qed.
End QafB.

Module QblA.
Import Qa36.
Import QafB QNJ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qoc Qn5 Qly QhK QmZ QNJ QV6 Q93 Qpc Q1k.
Open Scope N_scope.

Import QavI.
Import QaRr Qav QeP Qdv Qay QbF QaN3 Qmw QmW QaTr Qzi QzG QaTq.

Import QY5 QaVr QoS Qvd QxL Qai Qaa QaR QbS.
Import QuI Qdl Qec QbD.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import QBJ QnS Qu2.
Import Qafc Qn7 QaTy.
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
Import QG QN Qaq QaK QaR QJ Qaf.
Import Qaa QbF QdF QbA QbJ QcX QbH.
Import Qqb QqB Qai QbS QaO QSm QnS.
Import QiS Qabc QAH QWe.
Open Scope N_scope.

Open Scope N_scope.

Import QbF QbA QaK QcX Qqb Qaq Qb1 Qcm Qa0 QJ Qaa QWe QAH.
Lemma timed_finish_cursor input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
executing_frame_records start ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start QcX.finish_body fin ->lower<=clock fin ->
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
End QblA.

Module Qq6.
Import Qa36.
Import QafB QNJ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qoc Qn5 Qly QhK QmZ QNJ QV6 Q93 Qpc Q1k.
Open Scope N_scope.

Import QavI.
Import QaRr Qav QeP Qdv Qay QbF QaN3 Qmw QmW QaTr Qzi QzG QaTq.

Import QY5 QaVr QoS Qvd QxL Qai Qaa QaR QbS.
Import QuI Qdl Qec QbD.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import QBJ QnS Qu2.
Import Qafc Qn7 QaTy.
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
Import QG QN Qaq QaK QaR QJ Qaf.
Import Qaa QbF QdF QbA QbJ QcX QbH.
Import Qqb QqB Qai QbS QaO QSm QnS.
Import QiS Qabc QAH QWe.
Open Scope N_scope.
Open Scope N_scope.
Import QbF QbA QaK QcX Qqb Qaq Qb1 Qcm Qa0 QJ Qaa QWe QAH.
Import QblA.
Import QAA QeB.

 
Definition covered_starts (P:_ ->_ ->_ ->_ ->Prop):Prop:=
forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> request_start input=18 ->payload_start input=62 ->le64 input 474<=200000000 ->guest_input_length input<=134217712 ->
forall ctxt s0 k res t, decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->source_outcome res out -> P input ctxt s0 k.

 
Definition start_premises credit (_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory) k:Prop:=
let start:=set_clock k s0 in let root:=QG.entry_call in
timed_credit_bound start credit /\output_pair_checks start /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->executing_record_steps start(lower+1)) /\
(checked_live_saved_pairs start ->bounded_spill_transitions root start credit) /\
(forall b,reached root start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) /\
array_slots_at_builders start /\(checked_live_saved_pairs start ->withdrawal_prefix_frame start) /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->rollback_heads_above start lower).

 
Definition Indexed (_:N):Prop:=covered_starts(start_premises word_root_cap).

Theorem slot_timed_grant_indexed credit score:
quote_grant_score credit=Some score ->
(forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> request_start input=18 ->payload_start input=62 ->le64 input 474<=200000000 ->guest_input_length input<=134217712 ->
forall ctxt s0 k res t, decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->
let start:=set_clock k s0 in let root:=QG.entry_call in
timed_credit_bound start credit /\output_pair_checks start /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->executing_record_steps start(lower+1)) /\
(checked_live_saved_pairs start ->bounded_spill_transitions root start credit) /\
(forall b,reached root start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) /\
array_slots_at_builders start /\(checked_live_saved_pairs start ->withdrawal_prefix_frame start) /\
(forall lower,unpaired_releases_from root start(lower+1) ->saved_pair_words root start(lower+1) ->rollback_heads_above start lower)) ->
covered_starts(start_premises credit).
Proof. intros _ Producer;exact Producer. Qed.
End Qq6.

Module Qrg.
Import Qa36.
Import QafB QNJ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qoc Qn5 Qly QhK QmZ QNJ QV6 Q93 Qpc Q1k.
Open Scope N_scope.

Import QavI.
Import QaRr Qav QeP Qdv Qay QbF QaN3 Qmw QmW QaTr Qzi QzG QaTq.

Import QY5 QaVr QoS Qvd QxL Qai Qaa QaR QbS.
Import QuI Qdl Qec QbD.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import QBJ QnS Qu2.
Import Qafc Qn7 QaTy.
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
Import QG QN Qaq QaK QaR QJ Qaf.
Import Qaa QbF QdF QbA QbJ QcX QbH.
Import Qqb QqB Qai QbS QaO QSm QnS.
Import QiS Qabc QAH QWe.
Open Scope N_scope.
Open Scope N_scope.
Import QbF QbA QaK QcX Qqb Qaq Qb1 Qcm Qa0 QJ Qaa QWe QAH.
Import QblA.
Import QAA QeB Qq6 QuP.
 
Lemma covered_map (P Q:_ ->_ ->_ ->_ ->Prop):(forall input ctxt s0 k,P input ctxt s0 k ->Q input ctxt s0 k) ->covered_starts P ->covered_starts Q.
Proof. intros Step H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact(Step _ _ _ _(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)). Qed.
Lemma covered_both (P Q:_ ->_ ->_ ->_ ->Prop):covered_starts P ->covered_starts Q ->covered_starts(fun input ctxt s0 k=>P input ctxt s0 k /\Q input ctxt s0 k).
Proof. intros A B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;split;[exact(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)|exact(B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)]. Qed.
Definition start_setup (input:InputBlob) ctxt (s0:state 64 HostMemory.HostMemory) (k:N):Prop:=
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0.
Lemma covered_setup:covered_starts start_setup.
Proof. intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact D. Qed.

 
Definition start_facts (_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory) k:Prop:=
let start:=set_clock k s0 in let root:=QG.entry_call in
mapped start /\checked_live_saved_pairs start /\witness_setters_owned start /\state_root_disjoint_pools start /\
spill_transitions root start /\
(forall h,reached root start(function_body guestFn_run_frames)h ->mapped h ->exists n,gas_potential h n /\n<=word_root_cap) /\
reached_budget root start (function_body guestFn_mpt_set) running_set_price /\
reached_budget root start (function_body guestFn_mpt_root) unit_root_price /\
reached_budget root start (function_body guestFn_htab_truncate) (8+truncate_cost(2^64)) /\
(forall u,reached root start (function_body guestFn_decode_witness_to_mpt) u ->mapped u ->guest_arenas u).
End Qrg.

Module Qvt.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QbPE QMP QkZ QaYC Qwf QIx Q65 Qb3 QFU QHE.
Import Qx3 Qq6 Qrg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 

 
Definition all_starts (P:state 64 HostMemory ->Prop):Prop:=
covered_runs(fun input out=>forall ctxt s0 k res t, decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->P(set_clock k s0)).
 
Definition covered_budget p n:Prop:=covered_starts(fun _ _ s0 k=>reached_budget QG.entry_call (set_clock k s0) p n).

Inductive phase:=
| Oversized  
| Main  
| Merkle  
| Attempt  
| Init  
| Header  
| Block  
| Transactions  
| PayloadTrie  
| SystemCall  
| Withdrawals  
| Requests  
| AccessList  
| AccessCheck  
| StateRoot.  
Definition prices:=phase ->N.
Definition same_phase (a b:phase):bool:=match a,b with
| Oversized,Oversized|Main,Main|Merkle,Merkle|Attempt,Attempt|Init,Init|Header,Header|Block,Block
| Transactions,Transactions|PayloadTrie,PayloadTrie|SystemCall,SystemCall|Withdrawals,Withdrawals
| Requests,Requests|AccessList,AccessList|AccessCheck,AccessCheck|StateRoot,StateRoot=>true | _,_=>false end.
Lemma same_phase_eq a b:same_phase a b=true ->a=b.
Proof. destruct a,b;(reflexivity || discriminate). Qed.

 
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
reached_budget QG.entry_call start (function_body guestFn_htr_new_payload_request) hash ->
reached_budget QG.entry_call start (function_body guestFn_verify_stateless_new_payload) verify ->
reached_budget QG.entry_call start (function_body guestFn_main) (n+hash+verify))
| Merkle=>all_starts(fun start=>reached_budget QG.entry_call start (function_body guestFn_htr_new_payload_request) n)
| Attempt=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall init header block,
reached_budget QG.entry_call start (function_body guestFn_state_init) init ->
reached_budget QG.entry_call start (function_body guestFn_payload_header) header ->
reached_budget QG.entry_call start (function_body guestFn_execute_block) block ->
reached_budget QG.entry_call start (function_body guestFn_run_attempt) (n+init+header+block))
| Block=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall cost,
block_callees QG.entry_call start cost ->reached_budget QG.entry_call start tx_loop (4+cost loop_name) ->
reached_budget QG.entry_call start block_body (open_value cost (n,block_sites)))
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
Lemma block_costs_ok (start:state 64 HostMemory) p:let root:=QG.entry_call in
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

 
Lemma entry_from_main (s:state 64 HostMemory) n:mapped s ->
reached_budget QG.entry_call s (function_body guestFn_main) n ->
Qfz.work_at s QG.entry_call (1+n).
Proof.
intros M Body r t k.
refine (reached_quote_with_loops QG.entry_call s (fun _ _=>None) (only_call(strlit "main") n) _ QG.entry_call (1+n) Logic.I eq_refl s r t k (reached_root _ _) M).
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
assert(Try:reached_budget QG.entry_call (set_clock k s0) (function_body guestFn_run_attempt) (attempt_total p)).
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
End Qvt.

Module Qdw0.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QaLN.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg (p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q (seg r post)
| crepLang.If e q r => comparison_cost e + N.max (seg q post) (seg r post) + 1
| crepLang.While e q => comparison_cost e + 2 + post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some (_,None)=>1+(fee name+post-rate) | Some (_,Some (_,h))=>3+(fee name+N.max post (seg h post)-rate) end
| crepLang.Return es => comparisons es
| crepLang.Raise _ | crepLang.Break _ | crepLang.Continue _ => 0
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max (cycles q) (cycles r)
| crepLang.While e q => N.max (comparison_cost e+seg q 0) (cycles q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => cycles h
| _=>0 end.
Definition due {A} (r:option A) post:N:=match r with None=>post|_=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
seg p 0<=fee name /\ cycles p<=rate.
Definition segment_bound (g : @grader a F) cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s + due r post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower (crepLang.Call k name es) s + due r post <= seg (crepLang.Call k name es) post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn [grade_layer]; unfold call_parts; cbn [seg].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ injection E as <- <-;destruct k as [[vs [[eid h]|]]|]; cbn [call_exit_price due];generalize (rate*(crepSem.clock s-crepSem.clock (crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid 0 C loops_p ltac:(lia) body_run body_ok) as bound.
assert (paid : lower p sb + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock due]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u post Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post, crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s + due r post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u post C R cap_ok E ok;
try solve [cbn [seg grade_layer crep_block_ticks];destruct outcome;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock u));lia];
try solve [eapply call_segment; eassumption].
all: cbn [seg grade_layer cycles] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve [destruct outcome;[cbn [due grade_layer seg crep_block_ticks];generalize (rate*(crepSem.clock s-crepSem.clock u));lia|repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;discriminate]].
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t post C R cap_ok run ok). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
pose proof (IHp1 _ _ _ (seg p2 post) C ltac:(lia) cap_ok A okay) as left.
destruct o; [injection E as <- <-;cbn [due] in *; lia|]. cbn [due] in left.
pose proof (crepSem.evaluate_clock _ _ _ _ A).
pose proof (crepSem.evaluate_clock _ _ _ _ E).
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize (IHp2 _ _ _ post cs ltac:(lia) ltac:(lia) E ok). replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
- unfold branch_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; [specialize (IHp1 _ _ _ post C ltac:(lia) cap_ok E ok)|specialize (IHp2 _ _ _ post C ltac:(lia) cap_ok E ok)]; lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|injection E as <- <-;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock s)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [injection E as <- <-;reflexivity || (cbn [due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st 0 C ltac:(lia) ltac:(lia) body body_ok) as body_bound.
assert (paid : comparison_cost e+grade_layer lower p entry <= rate*(crepSem.clock s-crepSem.clock st)).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest]; try solve [injection E as <- <-;cbn [due];lia].
all: pose proof (small (crepLang.While e p) _ _ _ post cs R ltac:(lia) E ok) as more;
cbn [seg] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (execution_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u post C R cap_ok E ok; cbn [execution_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok. specialize (all (N.to_nat(crepSem.clock s)) p s r u 0 C R ltac:(lia) E ok). unfold crep_steps; lia.
Qed.
End Segments.
End Qdw0.

Module Qdw1.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr Qdw0.
Definition prgs:=List.map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) FrontendCrep.crep.
Definition fee_step r (f:funname->N):=
let m:=alist_to_fmap (List.map(fun p=>(fst p,seg f r (snd p) 0))prgs) in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r (n:nat):funname->N:=match n with O=>fun _=>0 | Datatypes.S k=>fee_step r (fees r k) end.
Definition fee38:=fees 38 4.
Definition entry_ok (f:funname->N) (p:funname * crepLang.prog 64):=
andb (N.leb (seg f 38 (snd p) 0) (f(fst p))) (N.leb (cycles f 38 (snd p)) 38).
Lemma checked_table:List.forallb (entry_ok fee38) prgs=true /\ fee38 (strlit "main")<=38.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate38 : table_rate fee38 38 (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
Proof.
intros name ns p H; rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct (ALOOKUP FrontendCrep.crep name) as [[args body]|] eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L.
pose proof (proj1 checked_table) as T.
rewrite List.forallb_forall in T.
specialize (T (name,crep_arith.simp_prog body) (List.in_map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) _ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (guest_crep_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> guest_entry_grade input mem k<=38*(k-crepSem.clock u).
Proof.
intros E ok. set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (crep_steps_bound fee38 38 _ rate38 (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)) as B.
assert (C:crepSem.code (priced_crep_state s)=FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold priced_crep_state; cbn [crepSem.code crepSem.set_code]. change (crepSem.code s) with (crepSem.code (guest_crep_initial input mem)).
rewrite guest_crep_code; reflexivity. }
specialize (B C (N.le_0_l _) run ok).
assert (Z:seg fee38 38 (crepLang.Call (a:=64) None (strlit "main") []) 0 = 0).
{ change (0+(fee38 (strlit "main")-38)=0). rewrite N.add_0_l;apply N.sub_0_le;exact (proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End Qdw1.

Module QbtA.
 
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
Import QbVh QbVi QG Qhv Qak.
Import Qbd4.
Local Opaque structured simplified guestAst sourceDeclarations.

 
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
intros price original. destruct (QG.source_run_of_terminating_cost input out events cap original price)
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
End QbtA.

Module Qb5Q.
 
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
Import QbVh QbVi QG Qhv Qak.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qbd4.
Import QaGO QbtA.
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
End Qb5Q.

Module QcD2.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbtA Qb5Q.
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
End QcD2.

Module Qbw9.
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

 
Import QbKW QbKX.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbKV.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaJS QaOL Qbf2 Qb88 Qpc.
Import LabPrice QbrU QbGa Qb87 QbKU QaPC.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.

 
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

 
End Qbw9.

Module QbNv.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbyF Qbw9.


 
Definition renamed_run input ms out fuel : Prop := exists wr v,
stackSem.evaluate(stackLang.Call None (inl 0) None,stackSem.set_clock fuel (named_start input ms))=
(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ word_outcome wr out.
Definition covered_starts (P:_ -> _ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms -> P input ms out.
Definition renamed_run_budget limit : Prop :=
covered_starts (fun input ms out=>exists fuel,fuel<=limit /\ renamed_run input ms out fuel).

 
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

 
End QbNv.

Module QcD3.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QaLN.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Definition premium (name:funname) : N :=
if bool_decide (name=strlit "op_dispatch") then 82 else 0.
Section Segments.
Context {a : N}.
Fixpoint segment_cost (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ e q => comparison_cost e + segment_cost q
| crepLang.Seq q r => segment_cost q + segment_cost r
| crepLang.If e q r => comparison_cost e + N.max (segment_cost q) (segment_cost r) + 1
| crepLang.While e q => comparison_cost e + 2
| crepLang.Call k name es => premium name + comparisons es + match k with
| None=>0 | Some (_,None)=>1 | Some (_,Some (_,h))=>segment_cost h+3 end
| _ => match crep_block_ticks p with Some x=>x|None=>0 end end.
Fixpoint loop_rate (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => loop_rate q
| crepLang.Seq q r | crepLang.If _ q r => N.max (loop_rate q) (loop_rate r)
| crepLang.While e q => N.max (comparison_cost e+segment_cost q) (loop_rate q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => loop_rate h
| _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Variable rate : N.
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
segment_cost p<=rate+premium name /\ loop_rate p<=rate.
Definition segment_bound (g : @grader a F) cap := forall p s r u,
crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s <= segment_cost p + rate*(crepSem.clock s-crepSem.clock u).
Lemma cost_chain x y b1 b2 k m n :
m<=k -> n<=m -> x<=b1+rate*(k-m) -> y<=b2+rate*(m-n) ->
x+y<=b1+b2+rate*(k-n).
Proof. intros; replace (k-n) with ((k-m)+(m-n)) by lia; rewrite N.mul_add_distr_l; lia. Qed.
Lemma call_segment lower cap s k name es r u :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> loop_rate (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower (crepLang.Call k name es) s <= segment_cost (crepLang.Call k name es)+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn [grade_layer]; unfold call_parts; cbn [segment_cost].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ destruct k as [[vs [[eid h]|]]|]; cbn [call_exit_price]; generalize (rate*(crepSem.clock s-crepSem.clock u)); lia. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid C loops_p ltac:(lia) body_run body_ok) as bound.
assert (paid : lower p sb <= premium name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u, crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s <= segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u C R cap_ok E ok;
try solve [cbn [segment_cost grade_layer crep_block_ticks]; apply N.le_add_r];
try solve [eapply call_segment; eassumption].
all: cbn [segment_cost grade_layer loop_rate] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t C R cap_ok run ok). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
pose proof (IHp1 _ _ _ C ltac:(lia) cap_ok A okay) as left.
destruct o; [injection E as <- <-; lia|].
pose proof (crepSem.evaluate_clock _ _ _ _ A).
pose proof (crepSem.evaluate_clock _ _ _ _ E).
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize (IHp2 _ _ _ cs ltac:(lia) ltac:(lia) E ok). eapply cost_chain; eassumption.
- unfold branch_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; [specialize (IHp1 _ _ _ C ltac:(lia) cap_ok E ok)|specialize (IHp2 _ _ _ C ltac:(lia) cap_ok E ok)]; lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|generalize (rate*(crepSem.clock s-crepSem.clock u)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [apply N.le_0_l|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st C ltac:(lia) ltac:(lia) body body_ok) as body_bound.
assert (paid : comparison_cost e+grade_layer lower p entry <= rate*(crepSem.clock s-crepSem.clock st)).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest]; try solve [injection E as <- <-; lia].
all: pose proof (small (crepLang.While e p) _ _ _ cs R ltac:(lia) E ok) as more;
cbn [segment_cost] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> loop_rate p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (execution_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u C R cap_ok E ok; cbn [execution_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok; eapply all; try eassumption; lia.
Qed.
End Segments.
End QcD3.

Module Qdw2.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QcD3.
Definition normalized_rate (ds : list (funname * (list N * crepLang.prog 64))) :=
List.fold_right (fun f acc => let p:=crep_arith.simp_prog (snd (snd f)) in
N.max (N.max (segment_cost p - premium (fst f)) (loop_rate p)) acc) 0 ds.
Lemma normalized_rate_sound ds :
table_rate (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap ds)) (normalized_rate ds).
Proof.
intros name ns p H; rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct (ALOOKUP ds name) as [[args body]|] eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L. induction ds as [|[f [xs q]] ds IH]; [contradiction|].
destruct L as [A|L]; cbn [normalized_rate List.fold_right snd fst].
- injection A as -> -> ->; lia.
- specialize (IH L); fold (normalized_rate ds); lia.
Qed.
Theorem guest_loop_rate_value : normalized_rate FrontendCrep.crep=103.
Proof. vm_compute; reflexivity. Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (guest_crep_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> guest_entry_grade input mem k<=103*(k-crepSem.clock u).
Proof.
intros E ok. set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (normalized_rate_sound FrontendCrep.crep) as table.
rewrite guest_loop_rate_value in table.
eapply (crep_steps_bound _ _ table (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)); [|apply N.le_0_l|exact run|exact ok].
unfold priced_crep_state; cbn [crepSem.code crepSem.set_code]. change (crepSem.code s) with (crepSem.code (guest_crep_initial input mem)).
rewrite guest_crep_code; reflexivity.
Qed.
End Qdw2.

Module Qb5R.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbmB.

Import QbyF QbPz Qbw9 QbNv Qbpe.


 
Definition word_inputs n : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
optimized_budget (compiled_word_start input ms) out events n.




 
Definition word_fuel f n := f*n+1.
 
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









 
Definition native_score f x y n := 23077+(x*word_fuel f n+y).
Theorem optimized_word_certificate_native f x y n : word_runs f -> native_rate x y -> word_inputs n ->
Certificate (with_budget baselineSubmission (native_score f x y n)) (finite (native_score f x y n)).
Proof. intros front rate cost. exact (certificate_at_native_rate x y (word_fuel f n) rate (front n cost)). Qed.

 







 
End Qb5R.

Module Qa98.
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
Import Qawt QawN Qa2y.

 
Definition work (a:N) := (asm_or_cbw a + asm_with_lab a)%type.
Definition line_work {a} (l:line a) : option (work a) := match l with
| Label _ _ _ => None | Asm x _ _ => Some (inl x) | LabAsm y _ _ _ => Some (inr y) end.
Definition line_cost {a} (cost:work a->N) (l:line a) : N :=
match line_work l with Some x=>cost x | None=>0 end.

Section Weight.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types (s t u:labSem.state a c ffi_t).

 
Definition lab_next s : option (labSem.state a c ffi_t) :=
if labSem.clock s =? 0 then None else
match labSem.evaluate_body (fun t=>(targetSem.TimeOut,t)) s with
| (targetSem.TimeOut,t)=>Some t | _=>None end.

Fixpoint weight_f (n:nat) s : N := match n with
| O=>0
| Datatypes.S n=>if labSem.clock s =? 0 then 0 else
match asm_fetch s with None=>0 | Some l=>
line_cost cost l+match lab_next s with Some t=>weight_f n t | None=>0 end end end.
 
Definition lab_weight s := weight_f (Datatypes.S (N.to_nat (labSem.clock s))) s.

Ltac body_cases :=
repeat match goal with
| |- context [match ?x with _ => _ end] =>
lazymatch x with context [match _ with _ => _ end] => fail | _ => idtac end;
let E := fresh "E" in destruct x eqn:E; cbn beta iota zeta end.



 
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

 

 
Definition paid t1 t2 (W:N) : Prop := exists ck, forall K,
labSem.evaluate (labSem.set_clock (labSem.clock t1+ck+K) t1)=
labSem.evaluate (labSem.set_clock (labSem.clock t2+K) t2) /\
lab_weight (labSem.set_clock (labSem.clock t1+ck+K) t1)<=
W+lab_weight (labSem.set_clock (labSem.clock t2+K) t2).
 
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

 
Section Conclusion.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types (s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).

 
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
End Qa98.

Module QblB.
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
Import Qawt QawN Qa2y Qa98.
Import ZArith.
Import Qa2y Qa7I.
Local Open Scope N_scope.

 
Record kinds (a:N) := mk_kinds {
k_inst : asm.inst a -> N; k_reg : N; k_cbw : N; k_share : memop -> N;
k_jump : N; k_cmp : N; k_loc : N; k_ffi : N; k_halt : N }.
Arguments mk_kinds {a}. Arguments k_inst {a}. Arguments k_reg {a}. Arguments k_cbw {a}.
Arguments k_share {a}. Arguments k_jump {a}. Arguments k_cmp {a}. Arguments k_loc {a}.
Arguments k_ffi {a}. Arguments k_halt {a}.

 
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

 
End QblB.

Module QbYy.
Import Base.
Import words.
Import asm.


Import QblB.
Open Scope N_scope.

 
Definition const_length (w:word 64) : N := let n := w2n w in
if (n <? 2^11) || (2^64-2^11 <=? n) then 1
else if (n <? 2^31) || (2^64-2^31 <=? n) then 2 else 6.

 
Definition inst_length (i:asm.inst 64) : N := match i with
| asm.Skip => 0
| asm.Const _ w => const_length w
| asm.Arith (asm.Shift ast.Ror _ _ (asm.Imm _)) => 3
| asm.Arith (asm.Shift ast.Ror _ _ (asm.Reg _)) => 5
| asm.Arith (asm.LongMul _ _ _ _) => 2
| asm.Arith (asm.AddCarry _ _ _ _) | asm.Arith (asm.AddOverflow _ _ _ _)
| asm.Arith (asm.SubOverflow _ _ _ _) => 6
| _ => 1 end.

 
Definition guest_kinds : kinds 64 := {|
k_inst := inst_length; k_reg := 1; k_cbw := 1; k_share := fun _ => 2;
k_jump := 2; k_cmp := 2; k_loc := 2; k_ffi := 2; k_halt := 3 |}.

 
End QbYy.

Module QbYz.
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
Import LabPrice QbrU QbVo QbVp QbVq.
Import QbGa.

Import Qb1N QbKU Qpc Qa98.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.



 
Definition need (x:work 64) (w:N) : N := match x with
| inl (ShareMem _ _ _)=>1
| inl (Asmi (JumpReg _))=>N.max 1 w
| inr (CallFFI _) | inr labLang.Halt=>1+w
| _=>w end.
Definition installs (x:work 64) := match x with inr Install=>true | _=>false end.

 
Definition covers_layout (cost:work 64->N) (source target_code:labLang.prog 64) := forall pc line,
asm_fetch_aux pc source=Some line ->
exists x,line_work line=Some x /\ need x (layout_price target_code pc)<=cost x /\ installs x=false.

 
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

 
Import QbKV.
Local Opaque guest_layout filtered_guest.
Definition guest_covered (cost:work 64->N) : bool := covered_by cost guest_layout.
Lemma guest_covered_layout cost layout labs : guest_covered cost=true -> guest_layout=Some (layout,labs) ->
snd (check_layout cost layout)=true.
Proof. exact (covered_by_layout cost guest_layout layout labs). Qed.
End QbYz.

Module QcY7.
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
Import LabPrice QbrU QbVo QbVp QbVq.
Import QbGa.

Import Qb1N QbKU Qpc Qa98.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
Import QblB QbYy QbYz QbKV.

 
Theorem guest_kinds_cover : guest_covered (kind_cost guest_kinds) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Opaque guest_layout.



 
End QcY7.

Module Qdw3.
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
Import QbrU.
Section SharedPrice.
Context {Ffi : Type}.
 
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
 
assert (Hstep : forall K, K <> 0 ->
targetSem.evaluate mc_conf (ffi s1) K ms1 =
targetSem.evaluate_body (fun mc ffi ms => targetSem.evaluate mc ffi (K - 1) ms) mc_conf (ffi s1) ms1)
by (intros K HK; rewrite targetSem.evaluate_eqn, (proj2 (N.eqb_neq _ _) HK); reflexivity).
assert (HnotinD : get_pc mc_conf.(target) ms1 NOTIN mc_conf.(prog_addresses) DIFF set mc_conf.(ffi_entry_pcs))
by (intros [_ H2]; apply H2, IN_set, MEM_In, Hmemp).
rewrite share_mem_op_split, Hgm in Hev.
destruct name.
-  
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
+  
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
+  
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
-  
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
+  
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
+  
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
End Qdw3.

Module QcD4.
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
Import LabPrice QbrU QbVo QbVp QbVq.
Import QbGa.

Import Qb1N QbKU Qpc Qa98 Qdw3 QbYz.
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




 
End QcD4.

Module QcY8.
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
Import Qa98.

 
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
End QcY8.

Module Qdw4.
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

 
Import QbKW QbKX Qa98 QcY8.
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
End Qdw4.

Module Qdw5.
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

 
Import QbKW QbKX.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbKV.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaJS QaOL Qbf2 Qb88 Qpc.
Import LabPrice QbrU QbGa Qb87 QbKU QaPC.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import Qbw9 Qa98 QbYz QcD4 Qdw4.

 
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
End Qdw5.

Module QceE.
Import ZArith NArith List Bool Lia.
Import Base.
Import words.
Import alist sptree.

Import stackLang.
Import Qa2y Qa7I QbPy QblB.
Import ListNotations.
Open Scope Z_scope.

 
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


 






 
Example rounds : let T := table_of (mk_data [] None) in let p : prog 64 := Loop (stackLang.Continue 0) in
wcost W 1 T p=None /\ wcost W 2 T p=Some nothing.
Proof. vm_compute; split; reflexivity. Qed.
End Tests.
End QceE.

Module QcD5.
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
Import Qawt QawN Qa2y Qa98.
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
-  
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
End QcD5.

Module Qdw6.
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
Import Qawt QawN Qa2y Qa7I Qb1B Qa98 QcD5 QblB Qcue.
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
End Qdw6.

Module Qdw7.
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
Import Qawt QawN Qa2y Qa7I Qb1B Qa98 QcD5 QblB.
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
End Qdw7.

Module Qdw8.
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
Import Qawt QawN Qa2y Qa7I Qb1B Qa98 QcD5 QblB.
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
-  
apply is_Skip_true in S1, S2; subst c1 c2.
destruct b; rewrite evaluate_Skip in He; injection He as <- <-.
all: destruct (skip1 eq_refl) as (e1 & X1 & Y1), (skip2 eq_refl) as (e2 & X2 & Y2).
all: exists (Z.max e1 e2), 0, t1; split; [cbn; rewrite X1, X2; reflexivity|]; split; [unfold spent; lia|]; rewrite append_List; apply wpost_refl; exact Hs.
-  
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
-  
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
-  
pose proof (@no_ret_correct a c ffi_t false c1 n l cs bs) as NR1. rewrite F1 in NR1. cbn [FST SND fst snd] in NR1.
pose proof (@no_ret_correct a c ffi_t false c2 n m1 cs bs) as NR2. rewrite F2 in NR2. cbn [FST SND fst snd] in NR2.
destruct nr1; [|destruct nr2]; cbn [FST fst] in Hci |- *;
rewrite ?append_Append, ?append_List in Hci |- *; rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
ci_split.
+   destruct b.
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
+   destruct b.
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
+   destruct b.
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
End Qdw8.

Module Qdw9.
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
Import Qawt QawN.
Import ZArith.

Import Qa2y Qa7I Qa98 QblB.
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

 
Lemma wpost_view r r' (s2:stackSem.state a c ffi_t) t1 t2 w (L L':list (line a)) n cs bs cs' bs' :
r<>None -> r'<>None -> halt_view r=halt_view r' ->
OPTION_MAP (fun x=>result_view x n cs bs) r'=OPTION_MAP (fun x=>result_view x n cs' bs') r ->
wpost (kind_cost W) r s2 t1 t2 w L n cs' bs' -> wpost (kind_cost W) r' s2 t1 t2 w L' n cs bs.
Proof.
intros A B C D H. unfold wpost in *. rewrite <- C, D. destruct (halt_view r); [exact H|].
destruct r as [x|]; [|congruence]. exact H.
Qed.

 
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
- destruct (N.eqb_spec k 0) as [->|nz]; [reflexivity|]. exact (Qcuf.level_tl _ _ nz).
- apply N.eqb_neq in stop. exact (Qcuf.level_tl _ _ stop).
Qed.

 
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
-  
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
-  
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

 


End WeightedLoop.
End Qdw9.

Module Qdxa.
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
Import Qawt QawN Qa2y Qa7I Qa98 QblB.
Import ZArith.
Open Scope N_scope.

 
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
End Qdxa.

Module Qdxb.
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
Import Qawt QawN Qa2y Qa7I QcLo Qa98 QblB.
Open Scope N_scope.

 
Lemma call_wrule_return {a} (W:kinds a) R dest F Q (r:option (result a)) b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge (call_wrule W R dest F Q None) r=Some e /\ (ofw (k_loc W+jump_cost W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold call_wrule. cbv zeta. rewrite EF. cbn [zshift option_map after].
rewrite charge_pmax, charge_pshift, EQ. apply zmax_right. reflexivity.
Qed.
 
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
-  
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
-  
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
End Qdxb.

Module Qdxc.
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
Import Qawt QawN QaGe QaGP QaHM QaHN.
Import Qa2y Qa7I Qcug Qa98 QblB.
Import Qcue Qdw6 Qdw7 Qdw8 Qdw9 Qdxa Qdxb.

Section WeightedState.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t).
Variables (W:kinds a) (R:Z) (T:table).

 
Lemma wcredited_state_step p s r u : evaluate(p,s)=(r,u) -> wcredited_state W R T s -> wcredited_state W R T u.
Proof.
intros E [C O]. destruct (evaluate_code_bitmaps p s r u E) as (k & Eo & Ec & _).
split.
- intros n q L; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (C n q L)|].
apply in_map_iff in M as (x & <- & M); apply In_GENLIST_iff in M as (i & bound & ->).
cbn in L; rewrite O in L; discriminate.
- intro i; rewrite Eo; unfold shift_seq; apply O.
Qed.
 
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
End Qdxc.

Module QcpE.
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
Import Qawt QawN Qa2y Qa7I Qa98 QblB QbPy QcLp QceE Qdxc.
Import ZArith FMapPositive.
Open Scope N_scope.

 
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

 
End QcpE.

Module Qdxd.
Import Base.
Import alist sptree.
Import ZArith.
Import Qa2y Qa7I QbPy QblB QceE QcpE QbYy.

Open Scope Z_scope.

 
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
 
Theorem guest_wentry_checked : wentry_ok 1888 guest_wdata 0 0=true.
Proof. vm_compute; reflexivity. Qed.
End Qdxd.

Module Qdxe.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.

Import QaTh.

Import Qb8W.


Import QbPy Qa98 QblB QbYy QceE QcpE Qdxd.
Import ZArith.
Open Scope N_scope.
Local Opaque StackNames.renamed.

 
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
End Qdxe.

Module Qb5S.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbyF Qbw9.

Import QbNv Qa98 QblB QbYy QbYz QcY7 Qdw5 Qdxe.

 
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

 
Definition weighted_score limit := 23077+(1888*limit+0).
Theorem weighted_run_certificate limit : renamed_run_budget limit ->
Certificate (with_budget baselineSubmission (weighted_score limit)) (finite (weighted_score limit)).
Proof. exact (certificate_at_native_rate 1888 0 limit guest_native_rate). Qed.
End Qb5S.

Module QceF.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbmB.

Import QbyF QbPz Qbw9 QbNv Qbpe.

Import Qb5R Qb5S.

 
Definition weighted_word_score n := native_score word_factor 1888 0 n.


Theorem optimized_word_certificate_weighted n : word_inputs n ->
Certificate (with_budget baselineSubmission (weighted_word_score n)) (finite (weighted_word_score n)).
Proof. exact (optimized_word_certificate_native word_factor 1888 0 n word_renamed_runs guest_native_rate). Qed.
End QceF.

Module Qboa.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.

Import QbmB QbtA Qb5Q QcD2.

 
Lemma loop_budget_at_clock input mem target_mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists fuel r u, fuel<=39*SUC cap /\
loopSem.evaluate (loopLang.Call None (Some first_name) [] None,guest_loop_initial input mem fuel target_mem)=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros M T price src.
destruct (crep_run_at_clock input mem out events cap M price src) as (q & v & E & O & _).
assert (ok:q<>Some crepSem.Error) by (intros ->; exact O).
pose proof (Qdw1.guest_entry_grade_bound _ _ _ _ _ E ok) as grade.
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
exists k r u, k<=39*SUC cap /\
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
exists k r u, k<=39*SUC cap /\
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbmB.

Import QbyF QbPz Qbw9 QbNv Qbpe.



Import Qb5R Qb5S QceF QbtA.

 
Definition covered_clock C : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> input_clock_budget input out C.

Theorem clock_word_inputs C : covered_clock C -> word_inputs (39*SUC C).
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

Definition clock_quote C := weighted_word_score (39*SUC C).


Theorem clock_certificate C : covered_clock C ->
Certificate (with_budget baselineSubmission (clock_quote C)) (finite (clock_quote C)).
Proof. intro cost. exact (optimized_word_certificate_weighted _ (clock_word_inputs C cost)). Qed.
End Qboa.

Module Qdxf.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.

Import QbmB QbtA Qb5Q QcD2.

 
Lemma loop_budget_at_clock input mem target_mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists fuel r u, fuel<=104*SUC cap /\
loopSem.evaluate (loopLang.Call None (Some first_name) [] None,guest_loop_initial input mem fuel target_mem)=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros M T price src.
destruct (crep_run_at_clock input mem out events cap M price src) as (q & v & E & O & _).
assert (ok:q<>Some crepSem.Error) by (intros ->; exact O).
pose proof (Qdw2.guest_entry_grade_bound _ _ _ _ _ E ok) as grade.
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
exists k r u, k<=104*SUC cap /\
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
exists k r u, k<=104*SUC cap /\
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
End Qdxf.

Module QcY9.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbmB.

Import QbyF QbPz Qbw9 QbNv Qbpe.



Import Qb5R Qb5S QceF QbtA Qdxf.

 
Definition covered_clock C : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> input_clock_budget input out C.

Theorem clock_word_inputs C : covered_clock C -> word_inputs (104*SUC C).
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

Definition clock_quote C := weighted_word_score (104*SUC C).


Theorem clock_certificate C : covered_clock C ->
Certificate (with_budget baselineSubmission (clock_quote C)) (finite (clock_quote C)).
Proof. intro cost. exact (optimized_word_certificate_weighted _ (clock_word_inputs C cost)). Qed.

 
End QcY9.

Module Qbhb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Fixpoint flows (b:Z) (allow:funname->Z) (p:prog 64):Z*Z:=
let own:=Z.of_N (statement_steps p) in
match p with
|Seq x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in
(own+Z.min g (a+h), own+a+c)
|If _ x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in
(own+Z.min 0(Z.min g h), own+Z.min a c)
|Dec _ _ _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in (own+Z.min 0 g,own+a)
|While _ q=>let g:=own+Z.min 0 (fst(flows b allow q)-b) in (g,g)
|Call k f _=>let g:=own+Z.min 0 (allow f-b+match k with Some(_,Some(_,(_,h)))=>Z.min 0 (fst(flows b allow h))|_=>0 end) in (g,g)
|DecCall _ _ f _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in (own+Z.min 0 (allow f-b+Z.min 0 g),own+allow f-b+a)
|Tick=>(own-b,own-b)
|_=>(own,own) end.
Definition surplus b allow p:=fst(flows b allow p).
Definition reserve_get (table:fmap funname Z) f:=match FLOOKUP table f with Some n=>n|None=>0 end.
Fixpoint safe b allow (p:prog 64):bool:=match p with
|Tick|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x && safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(statement_steps p)+snd(flows b allow q))&&safe b allow q
|Call (Some(_,Some(_,(_,h)))) _ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow (fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p && (allow f<=?surplus b allow p).

Local Open Scope N_scope.
Import QOZ.
Local Opaque evaluate.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall (st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [safe];intros C st u E;try discriminate C;
try solve[exact(while_catches_continue _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[r|] t] eqn:R;[injection E as -> _;exact (IH _ A _ _ R)|exact (IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst [[tag [var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as [[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Open Scope Z_scope.
 
Definition rates:list Z:=[6; 3; 2; 2; 3; 2; 2; 3; 2; 2; 3; 2; 2; 2; 2; 22; 50; 22; 13; 7; 4; 3; 6; 7; 2; 2; 5; 5; 5; 3; 3; 2; 4; 6; 3; 11; 13; 5; 5; 25; 7; 3; 7; 3; 3; 26; 22; 22; 22; 4; 4; 4;
4; 4; 17; 4; 2; 2; 7; 44; 5; 2; 4; 13; 3; 3; 8; 13; 13; 13; 13; 2; 6; 2; 6; 5; 5; 5; 5; 5; 15; 7; -1; 0; 6; 27; 2; 3; 27; 0; 5; 2; 2; 3; 14; 5; 3; 5; 2; -2; 3; 2; 3; 0;
5; 14; 2; 2; 5; 5; 5; 5; 4; 13; 2; 5; -1; -1; 2; 7; 3; 3; 5; 2; 2; 5; 5; 5; 5; 5; 5; 8; 5; 5; 5; 2; 2; 3; 2; 7; 5; 5; 6; 7; 2; 8; 3; 4; 7; 8; 8; 6; 7; 4; 8; 4; 5; 5; 5;
5; 3; 3; 5; 2; 2; 2; -3; 3; 5; -2; 1; -2; -2; -2; -5; 6; 4; -2; 1; 3; 2; -1; 2; -3; 5; 5; 3; 4; 5; 4; 5; -2; -1; 3; -2; -2; -2; -2; -2; -2; -2; -2; 2; 14; 4; 4; 14; 14;
1; -6; -1; -6; 5; 2; 1; 5; 1; 3; 5; 8; 3; 0; 2; 5; 4; 3; 1; 2; 1; -1; -1; -1; -1; 6; 6; 6; 2; 2; -2; 1; 2; 2; -1; -4; 8; -2; -5; 5; 5; 2; 2; 5; 2; -2; 4; 5; 5; 5; -3;
5; 2; 5; 5; 5; 5; 5; -5; 6; 2; 14; 4; 4; 14; 14; 14; 14; -2; -2; -2; 5; 2; 5; 5; 5; 5; 10; 5; 5; 8; 5; 7; -6; -1; 5; 2; 0; 4; -1; 2; 0; 6; 2; 1; 8; -2; -2; -2; -2; -2;
-2; -2; 8; 5; -3; -3; 2; -4; 2; 5; 3; 0; 0; 1; 1; 2; 5; 2; -1; 2; -1; 8; -3; -6; -9; 5; -12; 1; -12; 8; 2; 8; 2; 1; 1; 0; 4; 0; 2; 4; -1; 8; 2; 2; 4; 2; 5; 3; 3; -1; 8;
0; -1; -4; -4; -4; -1; 5; 10; 8; -1; -1; 5; -6; 1; 5; -2; -2; -2; -2; -2; -1; 4; -1; 2; 2; 5; 1; 1; 2; -1; 5; 4; 2; 4; 5; 2; 11; 4; 4; 1; 4; 3; 5; 8; 5; 5; 5; 5; 5; 5;
5; 7; 5; -2; 2; 0; 5; 0; 2; 7; 11; -1; -1; -5; 11; 5; 11; 4; 8; 1; 5; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 6; 1; 1; 3; 3; 3;
1; 1; 1; 3; 1; 1; 4; 3; 5; 3; 5; 11; 3; 3; 3; 6; 1; 0; 0; 1; 2; 1; 2; 3; 0; 3; 3; 3; 1; 3; 1; 5; 3; 7; 3; -1; 0; 1; 3; 1; 0; 3; 8; 3; 1; 3; 1; 3; 3; 3; 3; 3; 3; 3; -3;
2; 1; 1; 2; 3; 5; -4; -1; 5; 5; 5; -7; 2; 2; 2; 8; 2; 2; 2; 14; 2; 6; 5; -2; 14; 3; 10; 0; 5; -3; -3; 5; 2; 2; 2; 2; 1; 1; 1; 1; 1; 5; 5; 5; 5; 2; 4; 5; 6; 2; 6; 2; 2;
2; 3; 2; -2; 2; 3; 7; 5; 5; 4; 8; 4; 5; 5; 3; 5; 2; 2; 5; 5; 2; 3; 2; 5; 7; 7; 4; 5; 3; 2; -2; -2; 5; 2; 2; 2; 2; 2; 2; 3; 3; 3; 4; 6; 2; 4; 2; 2; 1; 1; 2; 2; 2; -8; 2;
-8; -6; 3; 3; 5; -4; -3; -11; 4; 4; 5; 5; 17; 35; 7; 4; 4; 2; 2; 2; 0; 2; 0; 6; 6; 51; 8; 2; -1; 8; 2; 2; 347; 5; 0; 3; 2; 1; 10; 3; 3; 3; 3; 3; 2; 3; 3; 3; 3; 3; -2;
-4; 2; 2; 1; 3; 3; 3; 2; -2; -3; -2; 2; 1; -4; -2; -3; 1; -2; 2; -4; -5; -31; 10; 5; 2; 4; 3; 5; -4; 1; -6; -2; -3; -4; 3; 2; 2; 5; -2; -1; -3; -4; -4; -2; -8; -4; -2;
-2; -3; -3; 2; -3; 5; 9; -2; -3; -2; -2; -4; -2; -9; 3; 6; 3; -9; 2; -8; -6; -9; -11; -42; -6; -13; -5; 5; 5; 5; 5; 5; 5; 5; -5; 5; 5; 5; 0; 5; 5; 3; 5; 5; 3; 5; 5; -3;
1; 5; 5; 5; 2; 50; -1; 1; -2; 4; -5; 2; 4; 0; -6; 5; 8; 8; 6; 5; -1; -12; -14; 5; -3; 1; -3; 1; -11; 5; 5; 2; 2; 2; 2; 2; 2; 2; 2; -14].
Definition guest_allow := reserve_get (FUPDATE_LIST FEMPTY
(List.combine (List.map fst (functions guestAst)) rates)).
Definition valid:=safe 5 guest_allow.
Example guest_rate:List.forallb (ok 5 guest_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example main_credit:guest_allow (strlit "main")= -14.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_allow.
Lemma checked_lookup (fs:list (funname*(list(varname*shape)*(prog 64*shape)))) b allow name args p rt :
List.forallb (ok b allow) fs=true ->
FLOOKUP (FUPDATE_LIST FEMPTY fs) name=Some(args,(p,rt)) ->
safe b allow p=true /\ allow name<=surplus b allow p.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct (ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as [A B];split;[exact A|apply Z.leb_le,B].
Qed.
Lemma rate_lookup name args p rt : FLOOKUP guest_table name=Some(args,(p,rt)) ->
valid p=true /\ guest_allow name<=surplus 5 guest_allow p.
Proof. exact(checked_lookup (functions guestAst) 5 guest_allow name args p rt guest_rate). Qed.
Lemma rate_callee {F} (s:state 64 F) name (vs:list (v 64)) p ls rt :
code s=guest_table -> lookup_code (code s) name vs=Some(p,(ls,rt)) ->
valid p=true /\ guest_allow name<=surplus 5 guest_allow p.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP guest_table name) as [[args [q sh]]|] eqn:L;[|discriminate].
destruct (andb _ _);[|discriminate];intros [= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
Local Opaque guest_table guest_allow statement_steps evaluate.
End Qbhb.

Module QcZa.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Import Qbhb.
Local Opaque guest_table guest_allow statement_steps evaluate.
Section Simulation.
Context {F:Type}.
Definition paid (p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
let balance:=(Z.of_N k+5*Z.of_N(clock(snd out))-5*Z.of_N(clock st))%Z in
(fst(flows 5 guest_allow p)<=balance)%Z /\
(fst out=None -> (snd(flows 5 guest_allow p)<=balance)%Z).
Definition priced_run (f:@subrun F) p := forall st k,valid p=true -> code st=guest_table ->
f p st=Some k -> paid p st k (evaluate(p,st)).
Ltac cash:=
unfold paid in *;cbn [fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar] in *;
repeat match goal with H:_ /\ _|-_=>destruct H end;
split;[|let D:=fresh in intro D;try discriminate D];
repeat match goal with H:?r=None -> _ |- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H] end;lia.
Lemma priced_layer lower : (forall p,priced_run lower p) ->
forall p,priced_run (work_layer statement_steps lower) p.
Proof.
intros low p;induction p;intros st k V M W.
all:try discriminate V.
all:try solve [lazymatch type of W with work_layer _ _ ?q _=_ =>
pose proof (source_cost_sound q 0 eq_refl st) end;
cbn [work_layer] in W;injection W as <-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn [safe] in V;try apply Bool.andb_true_iff in V as [V1 V2].
all:rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate;
cbn [work_layer] in W.
- destruct (eval st e) as [v|]; [destruct (bool_decide _)|]; try (try injection W as <-; cash).
destruct (work_layer statement_steps lower p _) as [n|] eqn:A; [|discriminate W].
pose proof (IHp (set_locals (locals st |+ (m,v)) st) _ V M A) as C. destruct (evaluate (p,_)); injection W as <-.
cash.
- destruct (work_layer statement_steps lower p1 st) as [n|] eqn:A;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E; try discriminate W;
pose proof (IHp1 _ _ V1 M A) as C; rewrite E in C; cbn [snd] in *.
+ injection W as <-; cash.
+ destruct (work_layer statement_steps lower p2 t) as [more|] eqn:B; [|discriminate].
pose proof (IHp2 _ _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cash.
- destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cash).
destruct (negb _); match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer statement_steps lower q t) eqn:A; [|discriminate W];
match goal with IH : priced_run _ q |- _ => pose proof (IH _ _ ltac:(assumption) M A) end end;
injection W as <-; cash.
- apply Z.leb_le in V1. unfold enters_loop in W. destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cash).
destruct (negb (bool_decide _)); [|try injection W as <-; cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cash|].
cbn [negb andb] in W. rewrite ?fix_clock_evaluate.
destruct (work_layer statement_steps lower p (dec_clock st)) as [n|] eqn:A;
destruct (evaluate (p,dec_clock st)) as [r t] eqn:E; try discriminate W.
pose proof (IHp (dec_clock st) _ V2 M A) as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
destruct r as [[]|];try solve[exfalso;apply No;reflexivity]; cbn [repeats_loop] in W;
try solve [injection W as <-; cash].
all: destruct (lower (While e p) t) as [more|] eqn:B; [|discriminate W];
pose proof (low (While e p) t _ Whole (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cash.
- rename V into V2. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cash].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee _ _ _ _ _ _ M L) as [valid credit]. unfold surplus in credit.
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. subst entry.
destruct r as [[]|]; destruct o as [[dest [[tag [var h]]|]]|]; cbn beta iota in W,V2;
try solve [injection W as <-; cash].
all: repeat match goal with
| |- context [if ?test then _ else _] => destruct test
| dest : option (varkind * _) |- _ => destruct dest as [[? ?]|]
| |- context [FLOOKUP ?m ?v] => destruct (FLOOKUP m v)
end; try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
try solve [injection W as <-; cash].
all: match goal with |- context [evaluate (?h,?u)] =>
destruct (lower h u) as [more|] eqn:B; [|discriminate W];
pose proof (low h u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D end;
injection W as <-; cash.
- rename V into V2. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cash].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee _ _ _ _ _ _ M L) as [valid credit]. unfold surplus in credit.
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. subst entry.
destruct r as [[]|]; cbn beta iota in W;
try solve [injection W as <-; cash].
destruct (andb _ _); [|injection W as <-; cash].
match type of W with context [lower ?q ?u] =>
destruct (lower q u) as [more|] eqn:B; [|discriminate W];
pose proof (low q u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D; destruct (evaluate (q,u)) end.
injection W as <-; cash.
Qed.
Theorem priced_work_clock p (s:state 64 F) k :
valid p=true -> code s=guest_table -> source_work statement_steps p s=Some k ->
paid p s k (evaluate(p,s)).
Proof.
assert (H:forall d p,priced_run (work_at statement_steps d) p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QcZa.

Module QbNw.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb86 QciH QNB QaN QaF QG Qak QN QUm QciI Qpc.
Open Scope N_scope.
Import ZArith.
Import QbtA Qx3 Qvt QcY9 Qbhb QcZa.
Local Opaque guest_allow evaluate.
Lemma entry_floor:fst(flows 5 guest_allow entry_call)=(-18)%Z.
Proof. unfold entry_call;cbn [flows fst];rewrite main_credit;reflexivity. Qed.
Definition charged_ticks (budget:N):=(budget+18)/5.
Theorem five_work_clock input out budget:
input_work_budget input out budget -> input_clock_budget input out (charged_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(source_work_total statement_steps entry_call (set_clock k s0)) as [n W].
pose proof(bounded _ _ _ _ _ _ D I E O W) as Price.
assert(M:panSem.code (set_clock k s0)=guest_table) by exact(evaluate_decls_functions _ _ s0 I).
pose proof(priced_work_clock entry_call (set_clock k s0) n eq_refl M W) as Paid.
rewrite E in Paid;unfold paid in Paid;destruct Paid as [P _];rewrite entry_floor in P.
cbn [snd clock set_clock] in P;unfold charged_ticks;lia.
Qed.
End QbNw.

Module QceG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb Qaz.
Import QvX.
Import Qcq Qsp Q2y.
Import Qg2 QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL Qke QJd Qto Qd4.
Import Qa3.
Import QD4.
Import Qhn QkB Qa2.
Import QhL QQb.
Import QaH QjA Qi5 Q21 QbE.

Import QbN QbU Qbd QbV Qgo Qxt QMM Qap Qgn QbX.

Import Qdp QJv QfO.
Lemma admission_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Gap BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(Gap hp old fresh Block Tx Group q I b len Seg)as Outside.
unfold segment_apart,receipt_region_size in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma admission_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->
(exists hp stop,heap_ptr_at s hp /\heap_ptr_at t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group Gap BoLo ArrLo (hp & stop & H & P & Le) Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(admission_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H Gap BoLo ArrLo I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(admission_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Gap BoLo ArrLo Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QceG.

Module Qbob.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Definition region_key (env:bool):=if env then strlit "te" else strlit "m".
Definition region_factory (env:bool):=if env then transaction_environment else fresh_message.
Definition region_store env (p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=region_key env) && (w2n off<=?192)
|_=>false end.
Definition region_cut env:=binding_before_sites(bind_key(region_key env))(region_store env)descriptor_tail.
Definition region_tail env:=match region_cut env with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example region_bindings:forall env,region_cut env=Some(DecCall(region_key env)One(descriptor_factory_name(region_factory env))[](region_tail env)) /\
keeps_local(region_key env)(region_tail env)&&nobind(region_key env)(region_tail env)=true.
Proof. destruct env;split;reflexivity. Qed.
Local Lemma region_store_location env p:region_store env p=true ->exists off e,
p=Store(Op asm.Add[Var Local(region_key env);Const off])e /\w2n off<=192.
Proof.
destruct p;try discriminate;unfold region_store;repeat match goal with
| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K & N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto.
Qed.
Theorem constructor_field_frame {F}(rows v:state 64 F)top frame env p:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows descriptor_tail v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->region_store env p=true ->
lexical_frame descriptor_tail v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
destruct(region_bindings env)as(Cut & Keep).
destruct(binding_before_sites_sound _ _ _ _ v u p Cut Visit Mark)as(mid & Before & Rest).
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before)))as At.
destruct(region_store_location env p Mark)as(off & value & -> & Small).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _ At (bound_run _ _ _ _ _ _ _ _ _ Enter))as To.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & _ & Look & _).
destruct(ProofBatch0081.QOs.factory_entries(region_factory env))as(Selected & ps & Fn).
assert(Eq:pc=descriptor_factory_body(region_factory env))by(eapply(mapped_body mid _ _ _ _ _ _ _ _ C Fn);exact Look);subst pc.
destruct(observed_output_floor ProofBatch0081.QOs.factory_start receipt_tail rows _ _ (w2n top)
ProofBatch0081.QOs.factory_floor_check (proj1 M) ltac:(pose proof receipt_array_cuts;tauto)
ltac:(exists top;split;[exact H|lia]) To Selected)as(hp & Heap & Old & Limit).
assert(Return:val=ValWord hp).
{ destruct env.
- destruct(new_environment_heap_prefix (set_locals ls(dec_clock mid)) last val C Run)as(ptr & P & -> & _);unfold heap_ptr_at in Heap,P;congruence.
- destruct(new_message_heap_prefix (set_locals ls(dec_clock mid)) last val C Run)as(ptr & P & -> & _);unfold heap_ptr_at in Heap,P;congruence. }
subst val.
pose proof(lreach_lkeep _ _ _ _ _ Keep Tail)as Slot.
assert(A:eval u (Op asm.Add[Var Local(region_key env);Const off])=Some(ValWord(hp+off)%w)).
{ apply increment_eval;unfold has_word;rewrite Slot;apply bind_same. }
assert(Low:w2n top<=w2n(hp+off)%w).
{ rewrite <-(n2w_w2n off),frame_slot_offset by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;cbn[ValWord]in E.
destruct(eval u value);[|injection E as _ <-;reflexivity];destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- exact(store_above u z _ _ _ (w2n top)(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Path (lreach_reached _ _ _ _ Visit))) A Low E a ltac:(lia)).
Qed.
End Qbob.

Module Qbhc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import Q4a QZH Qqp QH9 QTX Qa0 Qbq.
Local Lemma lreach_compose {F} p(s:state 64 F) q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End Qbhc.

Module QaNB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import Qbob Qbhc QZH.
Definition access_array_store (p:prog 64):=match p with
|Store(Var Local k)_ |Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "al_addrs")
|_=>false end.
Definition classified_middle_control p:=memory_only_control p || (counter_write p ||
(region_store true p || (region_store false p || access_array_store p))).
End QaNB.

Module QcZb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QaNB QbP.
Definition access_cut:=binding_before_sites(bind_key(strlit "al_addrs"))access_array_store descriptor_tail.
Definition access_tail:=match access_cut with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example access_binding:exists args,access_cut=Some(DecCall(strlit "al_addrs") One(strlit "alloc")args access_tail) /\
keeps_local(strlit "al_addrs")access_tail && nobind(strlit "al_addrs")access_tail=true.
Proof. eexists;split;reflexivity. Qed.
Local Example access_observer:forallb(excluded_entry(bind_key(strlit "al_addrs"))Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem access_store_base {F}(rows v u:state 64 F)top p:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows descriptor_tail v ->
lreach descriptor_tail v p u ->access_array_store p=true ->
exists hp,has_word u(strlit "al_addrs")hp /\w2n top<=w2n hp<=w2n heap_limit.
Proof.
intros M H Cap Path Visit Mark.
destruct access_binding as(args & Cut & Keep).
destruct(binding_before_sites_sound _ _ _ _ v u p Cut Visit Mark)as(mid & Before & Rest).
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before)))as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(observed_output_floor (bind_key(strlit "al_addrs")) receipt_tail rows mid _ (w2n top)
access_observer (proj1 M) ltac:(pose proof receipt_array_cuts;tauto)
ltac:(exists top;split;[exact H|lia]) At eq_refl)as(hp & Heap & Old & Limit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)].
{ subst p;discriminate Mark. }
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(size & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock mid)) last size val C Arg Run)as(ptr & Ptr & _ & _ & -> & _).
change(heap_ptr_at mid ptr)in Ptr;unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
exists hp;split;[unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Keep Tail);apply bind_same|lia].
Qed.
Import Qa6X.
Theorem first_access_store_frame {F}(rows v:state 64 F)top frame rhs:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows descriptor_tail v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
lexical_frame descriptor_tail v(fun st=>holds frame(memory st))(Store(Var Local(strlit "al_addrs"))rhs).
Proof.
intros M H Cap Path Cells u z r Visit E Good Held.
destruct(access_store_base rows v u top _ M H Cap Path Visit eq_refl)as(hp & Base & Low & High).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
exact(proj2(proj2(mapped_store_effect_before u z (Var Local(strlit "al_addrs")) rhs hp a r
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _ Visit)))
Base ltac:(lia) E))).
Qed.
End QcZb.

Module Qa99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QcZb QaNB Qcx2 QXK QTX QbHx Qa6X Qlr QaV Qbq Qkv.
Local Example tail_after_access:collect_sites access_array_store after_listed_rows=[].
Proof. reflexivity. Qed.
Local Example address_stores:collect_sites access_array_store descriptor_tail=[first_address_store;listed_address_store].
Proof. reflexivity. Qed.
Local Lemma copy_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach address_output_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite address_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QBl.selected_lexical_site _ _ _ _ access_array_store Tail eq_refl)as InTail.
rewrite tail_after_access in InTail;contradiction.
Qed.
Theorem access_stores_frame {F}(rows v:state 64 F)top frame p:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows descriptor_tail v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->access_array_store p=true ->
lexical_frame descriptor_tail v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
pose proof(ProofBatch0073.QBl.selected_lexical_site _ _ _ _ _ Visit Mark)as Both;rewrite address_stores in Both.
destruct Both as[<-|[<-|[]]].
- exact(first_access_store_frame rows v top frame _ M H Cap Path Cells u z r Visit E Good Held).
- destruct(access_store_base rows v u top _ M H Cap Path Visit Mark)as(hp & Base & Low & High).
destruct QcZb.access_binding as(args & Cut & Keep).
destruct(binding_before_sites_sound _ _ _ _ v u _ Cut Visit Mark)as(mid & Before & Rest).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
set(en:=set_var (strlit "al_addrs") val(set_locals(locals mid)last)) in *.
assert(A:has_word en(strlit "al_addrs")hp)by(unfold has_word in *;rewrite <-(lreach_lkeep _ _ _ _ _ Keep Tail);exact Base).
assert(Mm:mapped mid)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))))).
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
change(lreach address_output_builder en listed_address_store u)in Tail.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(copy_store_destination en u hp a Me A ltac:(lia) Tail)as(dst & V & Bound).
exact(proj2(proj2(mapped_store_effect_before u z listed_address_slot _ dst a r
(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ Tail)) V ltac:(lia) E))).
Qed.
End Qa99.

Module Qbjf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import Qa99 QaNB QaUz QbP Qag Qce.
Definition small_division_tail:=match function_body guestFn_udiv_small5 with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma division_by_five_frame {F}(s t:state 64 F)x ret:code s=guest_table ->has_word s(strlit "x")x ->
evaluate(function_body guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros C X E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(udiv_nonzero_frame en z v x (n2w 5) C eq_refl eq_refl ltac:(discriminate) Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound small_division_tail eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail)as R end.
exact(f_equal (@fst _ _) (eq_trans R D)).
Qed.
End Qbjf.

Module Qap5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import Qa99 QaNB Qbjf QS6 Qbr Qpz QpK QyO QhR QcK Qab QcW QjU.
Local Example transaction_output_observer:
forallb(cut_entry alloc_output_mark process_body_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark process_body_mark before_block_output QG.entry_call=true /\
before_cut alloc_output_mark process_body_mark before_block_output tx_body=false /\
forallb(excluded_entry process_body_mark Qcd.writer_family)(functions guestAst)=true /\
excludes_site process_body_mark Qcd.writer_family allocate_output=true /\
forallb(excluded_entry process_body_mark clear_family)(functions guestAst)=true /\excludes_site process_body_mark clear_family clear_output=true /\
process_body_mark output_init=false /\process_body_mark(Seq clear_output output_tail)=false /\process_body_mark tx_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qap5.

Module Qbdq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QatT Qcp QaUz QbP QaV.

Import Qpz Qa99 Qbjf QaqW QaNB Qap5 QawV QyO QhR QcW Qvl QLa QVL Qqh Qa6W QdG QmS.




Definition creation_args:list(exp 64):=[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(increment(strlit "sa")(n2w 0));Const(n2w 1)];Var Local(strlit "ct")].
End Qbdq.

Module Qa4A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QaBr Q06 QasR Qa6X QaV.
Inductive account_edit:=credit_balance|replace_balance|bump_nonce|clear_account.
Definition edit_function k:=match k with credit_balance=>guestFn_create_ether|replace_balance=>guestFn_set_account_balance|
bump_nonce=>guestFn_increment_nonce|clear_account=>guestFn_clear_account_preserving_balance end.
Definition edit_body k:=function_body(edit_function k).
Definition copied_field(p:prog 64):=match p with Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=strlit "a") &&(w2n off<=?48)|_=>false end.
Definition copied_scope(p:prog 64):=match p with
|Seq(Call _ f _) _=>bool_decide(f=strlit "acct_copy")|_=>false end.
Definition copy_cut k:=binding_before_sites copied_scope copied_field(edit_body k).
Definition copy_after k:=match copy_cut k with Some(Seq _ b)=>b|_=>Skip end.
Local Example edits_checked:forall k,copy_cut k=Some(Seq account_copy_call(copy_after k)) /\
keeps_local(strlit "a")(copy_after k)&&nobind(strlit "a")(copy_after k)=true.
Proof. destruct k;split;reflexivity. Qed.






Definition edit_name k:=match k with credit_balance=>strlit "create_ether"|replace_balance=>strlit "set_account_balance"|
bump_nonce=>strlit "increment_nonce"|clear_account=>strlit "clear_account_preserving_balance" end.
Definition edit_backend f:=existsb(fun k=>bool_decide(f=k))(map strlit["destroy_storage";"get_account";"modify_state_commit"]).
Definition edit_calls f:=edit_backend f ||bool_decide(f=strlit "acct_copy") ||returning_memory_reader 4 f.
End Qa4A.

Module QbAS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QaBr Q06 QasR Qa6X QaV.
Import Qbdq Qa4A QQq QOS QaNB.
Import QpK QhR QcW Qap5 Qpz QyO.
Import QcS QxM Qbv QjU.
Local Abbreviation code_body:=(function_body guestFn_get_code).
Definition code_table_writer f:=bool_decide(f=strlit "htab_set").






Local Abbreviation txcheck:=(function_body guestFn_check_transaction).
Definition lookup_table_frames {F} root (start:state 64 F) frame:=
lexical_frame_calls root start(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "get_account")) /\
(forall site u args body ls rt,lreach root start site u ->calls_here site(strlit "get_code")args ->
QJ.entry_call u(strlit "get_code")args body ls rt ->
lexical_frame_calls body(set_locals ls(dec_clock u))(fun st=>holds frame(memory st))code_table_writer).
End QbAS.

Module Qbjg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.

Import QaBr Q06 QasR Qa6X QaV.
Import Qbdq Qa4A QQq QOS QaNB.
Import QpK QhR QcW Qap5 Qpz QyO.
Import QcS Qbv QjU.
Import QbAS QxM Qob QawV QpL QbS.
Local Abbreviation acct:=(function_body guestFn_get_account).
Import QagC.
Definition commit_name f:=bool_decide(f=strlit "modify_state_commit")||bool_decide(f=strlit "destroy_storage").
Definition commit_body p:=p=function_body guestFn_destroy_storage \/p=function_body guestFn_modify_state_commit.
End Qbjg.

Module QbqQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD Qws QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QB9 Qbm QbY Qax QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ QaG.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QaNB QbP.
Import QaV Qbp QdG QsU QeJ Qa1 Qafl QawV Qbr.
Definition digest_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")|_=>false end.


Definition hash_cut:=binding_before_sites(bind_key(strlit "txh"))digest_site descriptor_tail.
Definition hash_tail:=match hash_cut with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QbqQ.

Module Qalt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbP QkD QbG QT Qav Qap QZ Qak QaG QbT QgO QQ Qpz QawV Qob Qab Qai QaNB Qaf QJ QJ5 Qaa QN Qa7 QG Qad Qbjg Qbdq Qap5 QoR QbqQ QaqW Qao QNW Qbjf Qae.
Open Scope N_scope.




Definition receipt_writers f:=existsb(fun k=>bool_decide(f=k))(map strlit
["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"htab_set";
"keccak256";"process_message_call";"recover_sender_with_chain_id"]).










Local Opaque evaluate guest_table guestAst.
End Qalt.
